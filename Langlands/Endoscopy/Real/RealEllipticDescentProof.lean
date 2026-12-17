import Langlands.Endoscopy.Real.RealEllipticDescentStatement
import Langlands.Endoscopy.Real.RealEllipticSpinProof

/-! # A diagram-fixed spin lift for a change of simple pinning -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticSpin EllipticWord Multiplicative

/-- Solve the consecutive ratio equations with final vector coordinate one,
then lift to the spin torus. -/
theorem realEllipticDescent : RealEllipticDescentStatement := by
  intro m _ c hc
  -- The scale on the difference starting at each ordinary coordinate.
  let d (i : Fin m) : ℂˣ :=
    if h : i.val + 1 < m then
      c (.inl ⟨(i, ⟨i.val + 1, h⟩), Nat.lt_succ_self _⟩, false)
    else c (.inr i, false)
  let a : Half m → ℂˣ
    | some i => ∏ k ∈ Finset.Ici i, d k
    | none => 1
  obtain ⟨t, ht⟩ := EllipticPosition.project_surjective realEllipticSpin a
  have hv (i : Half m) : t (ofAdd (axis i)) = a i := congrFun ht i
  refine ⟨t, (project_fixed t).mpr (by rw [ht]), ?_⟩
  rintro ⟨p,b⟩ h
  have hh := h
  rw [height_coroot] at hh
  rcases p with ⟨⟨i,j⟩, hij⟩ | i
  · cases b <;> simp only [level, first, second, Bool.false_eq_true, ↓reduceIte] at hh
    · have hsucc : i.val + 1 = j.val := by omega
      have hi : i.val + 1 < m := by omega
      have hI : Finset.Ici i = insert i (Finset.Ici j) := by
        ext k
        simp only [Finset.mem_Ici, Finset.mem_insert]
        omega
      have hnot : i ∉ Finset.Ici j := fun hmem => (not_le.mpr hij) (Finset.mem_Ici.mp hmem)
      rw [root, ofAdd_sub, map_div, hv, hv]
      simp only [first, second, a, hI, Finset.prod_insert hnot, mul_div_cancel_right]
      simp only [d, dite_eq_left hi, show (⟨i.val + 1, hi⟩ : Fin m) = j from Fin.ext hsucc]
    · omega
  · -- Both fork roots evaluate to the last ordinary coordinate.
    have hi : i.val + 1 = m := by
      cases b <;> simp only [level, first, second, Bool.false_eq_true, ↓reduceIte] at hh <;> omega
    have hI : Finset.Ici i = {i} := by
      ext k
      simp only [Finset.mem_Ici, Finset.mem_singleton]
      omega
    have ha : a (some i) = c (.inr i, false) := by
      simp only [a, hI, Finset.prod_singleton, d, dite_eq_right (by omega : ¬i.val + 1 < m)]
    cases b
    · rw [root, ofAdd_sub, map_div, hv, hv, first, second, ha, show a none = 1 from rfl, div_one]
    · rw [root, ofAdd_add, map_mul, hv, hv, first, second, ha, show a none = 1 from rfl, mul_one]
      exact hc (.inr i, true) h

end Langlands.Endoscopy.Real
