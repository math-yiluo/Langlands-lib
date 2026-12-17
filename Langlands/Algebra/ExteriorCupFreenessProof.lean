import Langlands.Algebra.ExteriorCupFreeness
import Langlands.Algebra.ExteriorSocleProof

/-! # Multiplication by invariant classes and the top exterior operator -/

universe u v w z t

namespace Langlands.Algebra

open ExteriorAlgebra Set.powersetCard

/-- A unit in the top image suffices for freeness when the exterior operators
are the uniquely determined coefficients of a multiplicative pullback. -/
theorem exteriorCupFreeness : ExteriorCupFreenessStatement.{u, v, w, z, t} := by
  intro F _ V _ _ I _ _ b R _ _ _ _ _ S _ α p c hc hinj hexp htop
  let B := b.ExteriorAlgebra
  have hzero : B ∅ = 1 := by
    unfold B
    rw [basis_apply_ofCard b Finset.card_empty]
    exact ιMulti_zero_apply _
  have hinv (x : R) (hx : ∀ s : Finset I, s.Nonempty → B s • x = 0) :
      α x = p x := by
    rw [hexp, Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · change c ∅ * p (B ∅ • x) = p x
      rw [hzero, one_smul, hc, one_mul]
    · intro s _ hs
      rw [hx s (Finset.nonempty_iff_ne_empty.mpr hs), map_zero, mul_zero]
  have hright (w z : R) (hz : α z = p z) :
      ∀ s, B s • (w * z) = (B s • w) * z := by
    suffices (fun s => B s • (w * z)) = (fun s => (B s • w) * z) from congrFun this
    apply hinj
    change ∑ s, c s * p (b.ExteriorAlgebra s • (w * z)) = _
    rw [← hexp, map_mul, hz, hexp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, map_mul]
  obtain ⟨y, u, hu⟩ := htop
  have hi : α (u : R) = p (u : R) := by
    apply hinv
    intro s hs
    have hd : ¬Disjoint s (Finset.univ : Finset I) := by
      rw [Finset.not_disjoint_iff_nonempty_inter, Finset.inter_univ]
      exact hs
    have hm : B s * B Finset.univ = 0 :=
      basis_mul_of_not_disjoint b (ofCard (s := s) rfl) (ofCard (s := Finset.univ) rfl) hd
    rw [hu, ← mul_smul, hm, zero_smul]
  have hi' : α (↑u⁻¹ : R) = p (↑u⁻¹ : R) := by
    have h : Units.map α.toMonoidHom u = Units.map p.toMonoidHom u := Units.ext hi
    exact congrArg (fun v : Sˣ => (↑v⁻¹ : S)) h
  apply exteriorSocle F V I b R
  intro x hx
  have hz : α (↑u⁻¹ * x) = p (↑u⁻¹ * x) := by rw [map_mul, map_mul, hi', hinv x hx]
  refine ⟨y * (↑u⁻¹ * x), ?_⟩
  rw [hright y _ hz, ← hu, Units.mul_inv_cancel_left]

end Langlands.Algebra
