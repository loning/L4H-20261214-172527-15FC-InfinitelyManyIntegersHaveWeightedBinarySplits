import Target

open scoped BigOperators

private theorem consecutiveSum (n t : ℕ) :
    ∑ i : Fin t, (((n + i.val + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (n + i.val + 1)) =
      ((n + 2 : ℕ) : ℚ) / (2 : ℚ)^n -
        ((n + t + 2 : ℕ) : ℚ) / (2 : ℚ)^(n + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at *
      rw [ih]
      rw [show n + (t + 1) = n + t + 1 by omega, pow_succ]
      push_cast
      ring

private theorem doubleLePower (t : ℕ) : 2 * t + 2 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [pow_succ]
      omega

/-- Borwein and Loring, Proposition 1, with their M equal to t + 2. -/
theorem wishpool_solution : wishpool_target_prop := by
  change Set.Infinite {n : ℕ | 0 < n ∧ erdos261FiniteSplit n}
  apply Set.infinite_of_forall_exists_gt
  intro bound
  let t := bound + 2
  let n := 2 ^ (t + 1) - (t + 2)
  have powerBound := doubleLePower t
  have growth : t ≤ n := by dsimp [n]; omega
  have identity : n + t + 2 = 2 ^ (t + 1) := by dsimp [n]; omega
  have hlength : t = bound + 2 := rfl
  have hpositive : 0 < n := by omega
  have hunbounded : bound < n := by omega
  refine ⟨n, ⟨hpositive, ?_⟩, hunbounded⟩
  refine ⟨t, by omega, fun i => n + i.val + 1, ?_, fun _ => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  · intro i j h
    change n + i.val + 1 = n + j.val + 1 at h
    exact Fin.ext (by omega)
  · rw [consecutiveSum n t, identity, Nat.cast_pow, Nat.cast_ofNat, pow_add (2 : ℚ) n t,
      pow_succ (2 : ℚ) t]
    push_cast
    field_simp
    ring
