import Langlands.Endoscopy.Cover.GaugeEvaluation
import Langlands.Endoscopy.Cover.GenuineComparison

/-! # Unique comparison in a fixed gauge -/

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
  {L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {M : ordinaryCocycles (torusAction F E T) π →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ)}
  {hM : IsOrdinaryTorusLLC (torusAction F E T) π M}
  {hd : BoundedCochainLifting (torusAction F E T) π}
  (hcompat : ∀ z z', (∀ w, restrictDual F K E T (z'.val w) = z.val w) → M z' = L z)
  {J : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q}
  (hJ : P.IsCorrespondence q art L J)
  (hcov : TorusCoverAt (torusAction F E T) π M hM hd)

include hT in
theorem comparison_eval {p : D.Gauge} {e : A.groupAt π M hM hd p ≃ₜ* D.DoubleCover}
    (he : A.IsComparison π M hM hd q art p e) {χ} (hc : D.IsChi χ) (hcc : D.IsContinuous χ)
    {θ} (hθ : D.HasChiCharacter χ θ) {C : D.WeilChoice q}
    {b : BoundedPairs (torusAction F E T) π} (hb : negativeDifferential _ π b = A.t p)
    {z : ordinaryCocycles (torusAction F E T) π} (hz : Factors (art := art) p C χ b z)
    (u : UniversalTorusCover _ π M hM) :
    θ.val (e (A.fromUniversal π M hM hd p u)) = twistedEvaluation b z u := by
  obtain ⟨z', hz', he'⟩ := he.2.2 χ hc hcc θ hθ C b hb
  have h : z' = z := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    apply mul_left_cancel (a := (BoundedPairs.rep _ π b).val.2 w)
    apply (restrictDualEquiv F K E T hT).injective
    exact (hz' w).trans (hz w).symm
  subst z'
  exact he' u

variable (hP : P.Coherent) (hD : TopologicalGroup.IsSES D.inl D.projection)

include hT hq hcompat hJ hcov hP hD in
theorem existsUnique_comparison (p : D.Gauge) {χ} (hc : D.IsChi χ) (hcc : D.IsContinuous χ)
    {θ} (hθ : D.HasChiCharacter χ θ) (C : D.WeilChoice q) :
    ∃! e, A.IsComparison π M hM hd q art p e := by
  obtain ⟨b, hb⟩ := hd (A.t p)
  obtain ⟨z, hz, ψ, hψ⟩ := A.exists_evaluation hT hq hJ hcov p hc hcc hθ C b hb
  let X := torusExtension _ π M hM hd (A.sign p)
  have hX : TopologicalGroup.IsSES X.inl X.rightHom := (hcov.2.2.2.2 2 (A.sign p)).1
  have hh (c) (h : negativeDifferential _ π c = A.t p) : negativeDifferential _ π (b * c) = 1 := by
    rw [map_mul, hb, h, ← sq, A.cocycle_sq hT hP]
  have hs (x : A.groupAt π M hM hd p) (y : D.DoubleCover) (h : X.rightHom x = D.projection y) :
      ψ.val x ^ 2 = θ.val y ^ 2 := by
    obtain ⟨u, hu⟩ := (universalTorusExtension _ π M hM hd).rightHom_surjective (D.projection y)
    have hu' : X.rightHom (A.fromUniversal π M hM hd p u) = D.projection y := hu
    rw [GenuineCharacter.sq_eq_of_same_base hX ψ (h.trans hu'.symm), hψ, sq, sq]
    exact evaluation_product hcompat hJ p hc hcc hθ hc hcc hθ hz hz (hh b hb) u y hu.symm
  obtain ⟨e, hei, hep, heψ⟩ := GenuineCharacter.comparison hX ψ hD θ hs
  refine ⟨e, ⟨hei, hep, ?_⟩, ?_⟩
  · intro χ' hc' hcc' θ' hθ' C' b' hb'
    obtain ⟨z', hz', _⟩ := A.exists_evaluation hT hq hJ hcov p hc' hcc' hθ' C' b' hb'
    refine ⟨z', hz', fun u => ?_⟩
    have hprod := evaluation_product hcompat hJ p hc hcc hθ hc' hcc' hθ' hz hz' (hh b' hb')
      u (e (A.fromUniversal π M hM hd p u)) (hep _)
    rw [heψ, hψ] at hprod
    exact mul_left_cancel hprod.symm
  · intro f hf
    apply ContinuousMulEquiv.ext
    intro x
    apply GenuineCharacter.joint_injective hD θ
    · exact (hf.2.1 x).trans (hep x).symm
    obtain ⟨u, hu⟩ := (universalTorusExtension _ π M hM hd).rightHom_surjective (X.rightHom x)
    obtain ⟨ε, hε, _⟩ := GenuineCharacter.fibre hX ψ x (A.fromUniversal π M hM hd p u) hu.symm
    have hf' : f (X.inl ε) = D.inl ε := hf.1 ε
    rw [hε, map_mul f, map_mul e, hf', hei, map_mul, map_mul, heψ, hψ,
      A.comparison_eval hT hf hc hcc hθ hb hz]

end CoverDatum.TitsSystem.AbsolutePushouts
end Langlands.Endoscopy.Cover
