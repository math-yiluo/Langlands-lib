import Langlands.Endoscopy.Cover.GaugeComparison

/-! # The evaluation formula for changes between gauge presentations -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped CategoryTheory.MonObj

universe u v w

namespace CoverDatum.TitsSystem.AbsolutePushouts

variable {F K E : Type u} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E] [IsGalois F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  {R : Type v} [Finite R] {D : CoverDatum F K T R} {P : D.TitsSystem}
  (A : P.AbsolutePushouts E)
  {W : Type w} [Group W] [TopologicalSpace W] {π : W →ₜ* (E ≃ₐ[F] E)}
  {q : W →ₜ* (K ≃ₐ[F] K)} (hq : ∀ w, (π w).restrictNormal K = q w)

variable [TopologicalSpace F] [TopologicalSpace K] {art : Subgroup W → W → Kˣ}
  {M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {hM : IsOrdinaryTorusLLC (torusAction F E T) π M}
  {hd : BoundedCochainLifting (torusAction F E T) π}
  (hPar : D.ParameterFormulas q art)

include hT hq hPar in
theorem equal_twists (hM : IsOrdinaryTorusLLC (torusAction F E T) π M)
    (p r : D.Gauge) {χ} (hc : D.IsChi χ) (hcc : D.IsContinuous χ) (C : D.WeilChoice q)
    {b c : BoundedPairs (torusAction F E T) π}
    (hb : ∀ w, restrictDual F K E T ((BoundedPairs.rep _ π b).val.2 w) =
      D.gaugeChange r p ((π w).restrictNormal K))
    {z z' : ordinaryCocycles (torusAction F E T) π}
    (hz : Factors (art := art) r C χ c z) (hz' : Factors (art := art) p C χ (c * b) z') :
    M z = M z' := by
  obtain ⟨a, ha⟩ := (hPar.2.2 χ hc hcc).2.1 r p C C
  let e := restrictDualEquiv F K E T hT
  refine (hM.2.1 z z').mpr ⟨e.symm a, fun w => ?_⟩
  apply mul_left_cancel (a := (BoundedPairs.rep _ π (c * b)).val.2 w)
  apply e.injective
  have he : restrictDual F K E T (e.symm a) = a := e.apply_symm_apply a
  change restrictDual F K E T ((BoundedPairs.rep _ π (c * b)).val.2 w * z'.val w) =
    restrictDual F K E T (((BoundedPairs.rep _ π c).val.2 w * (BoundedPairs.rep _ π b).val.2 w) *
      (e.symm a * z.val w * (π w • (e.symm a)⁻¹)))
  rw [hz', ha, ← hz]
  simp only [map_mul, restrictDual_smul F K E T hT, hb, hq, map_inv, he]
  ac_rfl

variable (hP : P.Coherent) (hD : TopologicalGroup.IsSES D.inl D.projection)

include hT hq hPar hP hD in
theorem isGaugeTransition [FiniteDimensional F K]
    (e : ∀ p, A.groupAt π M hM hd p ≃ₜ* D.DoubleCover)
    (he : ∀ p, A.IsComparison π M hM hd q art p (e p))
    (p r : D.Gauge) (hsq : ∀ s, D.gaugeChange r p s ^ 2 = 1)
    {χ} (hc : D.IsChi χ) (hcc : D.IsContinuous χ) {θ} (hθ : D.HasChiCharacter χ θ) :
    A.IsGaugeTransition π M hM hd p r (comparisonTransition e p r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ε
    apply (e r).injective
    rw [comparisonTransition_apply, (he p).1, (he r).1]
  · intro x
    rw [← (he r).2.1, comparisonTransition_apply, (he p).2.1]
  obtain ⟨b, hb, hb', hb2⟩ := A.exists_boundedGaugeChange hT hP π p r hsq
  refine ⟨b, hb, hb', ?_⟩
  obtain ⟨C⟩ := hPar.1
  obtain ⟨c, hc'⟩ := hd (A.t r)
  have hcb : negativeDifferential _ π (c * b) = A.t p := by
    rw [map_mul, hc', hb, ← mul_div_assoc, ← sq, A.cocycle_sq hT hP, one_div]
    exact inv_eq_iff_mul_eq_one.mpr (by rw [← sq, A.cocycle_sq hT hP])
  obtain ⟨z, hz, hv⟩ := (he r).2.2 χ hc hcc θ hθ C c hc'
  obtain ⟨z', hz', hv'⟩ := (he p).2.2 χ hc hcc θ hθ C (c * b) hcb
  have heq := equal_twists hT hq hPar hM p r hc hcc C (c := c) hb' (z := z) (z' := z') hz hz'
  intro u
  let ε : rootsOfUnity 2 ℂ := ⟨Circle.toUnits (u.val.2 b), (mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow, ← map_pow, hb2, map_one, map_one])⟩
  refine ⟨ε, rfl, ?_⟩
  apply (e r).injective
  rw [comparisonTransition_apply, map_mul, (he r).1]
  apply GenuineCharacter.joint_injective hD θ
  · rw [(he p).2.1, map_mul, (hD.mulExact _).mpr ⟨ε, rfl⟩, one_mul, (he r).2.1]
    rfl
  · rw [hv', map_mul θ.val, θ.property, hv, heq, map_mul, map_mul]
    change Circle.toUnits (u.val.2 c) * Circle.toUnits (u.val.2 b) * M z' u.val.1 =
      Circle.toUnits (u.val.2 b) * (Circle.toUnits (u.val.2 c) * M z' u.val.1)
    ac_rfl

end CoverDatum.TitsSystem.AbsolutePushouts
end Langlands.Endoscopy.Cover
