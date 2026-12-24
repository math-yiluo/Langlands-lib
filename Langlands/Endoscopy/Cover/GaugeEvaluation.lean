import Langlands.Endoscopy.Cover.BoundedGaugeChange

/-! # Evaluation of inflated parameters on the universal torus cover -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped CategoryTheory.MonObj

universe u v w

section Products

variable {Γ N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup N]
  {ρ : Representation ℤ Γ N} {W : Type w} [Group W] [TopologicalSpace W] {π : W →ₜ* Γ}
  {S : Type*} [CommGroup S] [TopologicalSpace S]
  {M : ordinaryCocycles ρ π →* (S →ₜ* ℂˣ)} {hM : IsOrdinaryTorusLLC ρ π M}

/-- Evaluation of a bounded pair times the ordinary character of its twist. -/
def twistedEvaluation (b : BoundedPairs ρ π) (z : ordinaryCocycles ρ π)
    (u : UniversalTorusCover ρ π M hM) : ℂˣ := Circle.toUnits (u.val.2 b) * M z u.val.1

theorem twistedEvaluation_mul (b c : BoundedPairs ρ π) (z z' : ordinaryCocycles ρ π)
    (hbc : negativeDifferential ρ π (b * c) = 1) :
    ∃ d : ordinaryCocycles ρ π,
      (∀ w, d.val w = ((BoundedPairs.rep ρ π b).val.2 w * z.val w) *
        ((BoundedPairs.rep ρ π c).val.2 w * z'.val w)) ∧
      ∀ u : UniversalTorusCover ρ π M hM,
        twistedEvaluation b z u * twistedEvaluation c z' u = M d u.val.1 := by
  let k : (negativeDifferential ρ π).ker := ⟨b * c, hbc⟩
  refine ⟨kernelCocycle ρ π k * (z * z'), ?_, ?_⟩
  · intro w
    change ((BoundedPairs.rep ρ π b).val.2 w * (BoundedPairs.rep ρ π c).val.2 w) *
      (z.val w * z'.val w) = _
    exact mul_mul_mul_comm _ _ _ _
  · intro u
    have h : Circle.toUnits (u.val.2 (b * c)) = M (kernelCocycle ρ π k) u.val.1 := by
      change Circle.toUnits (u.val.2 k.val) = _
      rw [u.property k]
      exact Units.ext rfl
    unfold twistedEvaluation
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, h, map_mul, map_mul]
    rfl

end Products

namespace CoverDatum.TitsSystem.AbsolutePushouts

variable {F K E : Type u} [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E] [IsGalois F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  {R : Type v} [Finite R] {D : CoverDatum F K T R} {P : D.TitsSystem}
  (A : P.AbsolutePushouts E)
  {W : Type w} [Group W] [TopologicalSpace W] {π : W →ₜ* (E ≃ₐ[F] E)}
  {q : W →ₜ* (K ≃ₐ[F] K)} (hq : ∀ w, (π w).restrictNormal K = q w)

include hT hq in
theorem liftParameter (p : D.Gauge) (φ : ParameterLift (P.cocycle p) q) :
    ∃ c : ParameterCochain (A.t p) π, ∀ w,
      restrictDual F K E T (c.val w) = (φ.val w).left := by
  let e := restrictDualEquiv F K E T hT
  let f : C(W, AnalyticDual (torusAction F E T)) :=
    ⟨fun w => e.symm (φ.val w).left, e.symm.continuous.comp
      ((NormalizedTwoCocycle.Extension.continuous_left _).comp φ.val.continuous)⟩
  have hf (w) : restrictDual F K E T (f w) = (φ.val w).left := e.apply_symm_apply _
  have hr (w) : (φ.val w).right = q w := φ.property w
  refine ⟨⟨f, ?_⟩, hf⟩
  intro w v
  apply e.injective
  change restrictDual F K E T (f (w * v)) = restrictDual F K E T
    (f w * (π w • f v) * lCocycle (A.t p) (π w, π v))
  rw [hf, map_mul, NormalizedTwoCocycle.Extension.mul_left, hr, hr, map_mul, map_mul,
    restrictDual_smul F K E T hT, hf, hf, A.inflation, hq, hq]

variable [TopologicalSpace F] [TopologicalSpace K] {art : Subgroup W → W → Kˣ}
  {L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {hM : IsOrdinaryTorusLLC (torusAction F E T) π M}
  {hd : BoundedCochainLifting (torusAction F E T) π}
  (hcompat : ∀ z z', (∀ w, restrictDual F K E T (z'.val w) = z.val w) → M z' = L z)
  {J : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q}
  (hJ : P.IsCorrespondence q art L J)
  (hcov : TorusCoverAt (torusAction F E T) π M hM hd)

/-- Factorization of a finite parameter as a bounded pair and an ordinary twist. -/
def Factors (p : D.Gauge) (C : D.WeilChoice q) (χ : R → Kˣ → ℂˣ)
    (b : BoundedPairs (torusAction F E T) π) (z : ordinaryCocycles (torusAction F E T) π) : Prop :=
  ∀ w, restrictDual F K E T ((BoundedPairs.rep _ π b).val.2 w * z.val w) =
    C.chiParameter art p χ w

include hT hq hJ hcov in
theorem exists_evaluation (p : D.Gauge) {χ} (hc : D.IsChi χ) (hcc : D.IsContinuous χ)
    {θ} (hθ : D.HasChiCharacter χ θ) (C : D.WeilChoice q)
    (b : BoundedPairs (torusAction F E T) π) (hb : negativeDifferential _ π b = A.t p) :
    ∃ z : ordinaryCocycles (torusAction F E T) π, Factors (art := art) p C χ b z ∧
      ∃ ψ : GenuineCharacter (torusExtension _ π M hM hd (A.sign p)).inl,
        ∀ u : UniversalTorusCover _ π M hM,
          ψ.val (A.fromUniversal π M hM hd p u) = twistedEvaluation b z u := by
  obtain ⟨φ, hφ, _⟩ := hJ.1 p χ hc hcc θ hθ C
  obtain ⟨c, h⟩ := A.liftParameter hT hq p φ
  obtain ⟨e, he, _⟩ := ((hcov.2.2.2.2 2 (A.sign p)).2.2.2 (A.t p) (A.evaluation p)).2
  obtain ⟨z, hz, hz'⟩ := he c b hb
  refine ⟨z, ?_, e (Quot.mk _ c), hz'⟩
  intro w
  rw [← hz, h, hφ]

omit [IsGalois F K] in
include hJ hcompat in
theorem evaluation_product (p : D.Gauge) {χ χ'} (hc : D.IsChi χ) (hcc : D.IsContinuous χ)
    {θ} (hθ : D.HasChiCharacter χ θ) (hc' : D.IsChi χ') (hcc' : D.IsContinuous χ')
    {θ'} (hθ' : D.HasChiCharacter χ' θ') {C C' : D.WeilChoice q}
    {b b' : BoundedPairs (torusAction F E T) π} {z z' : ordinaryCocycles (torusAction F E T) π}
    (hz : Factors (art := art) p C χ b z) (hz' : Factors (art := art) p C' χ' b' z')
    (hbb : negativeDifferential _ π (b * b') = 1)
    (u : UniversalTorusCover _ π M hM) (y : D.DoubleCover) (hy : D.projection y = u.val.1) :
    twistedEvaluation b z u * twistedEvaluation b' z' u = θ.val y * θ'.val y := by
  obtain ⟨φ, hφ, hφ'⟩ := hJ.1 p χ hc hcc θ hθ C
  obtain ⟨ψ, hψ, hψ'⟩ := hJ.1 p χ' hc' hcc' θ' hθ' C'
  obtain ⟨d, hd, hd'⟩ := hJ.2.2.1 p θ θ' φ ψ hφ' hψ'
  obtain ⟨a, ha, ha'⟩ := twistedEvaluation_mul (hM := hM) b b' z z' hbb
  have h : M a = L d := by
    apply hcompat
    intro w
    rw [ha, map_mul, hz, hz', hd, hφ, hψ]
  rw [ha', h, ← hy, hd']

end CoverDatum.TitsSystem.AbsolutePushouts
end Langlands.Endoscopy.Cover
