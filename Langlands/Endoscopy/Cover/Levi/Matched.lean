import Langlands.Endoscopy.Cover.Levi.Points
import Langlands.Endoscopy.Cover.Levi.WeilTwist
import Langlands.Endoscopy.Cover.GenuineCorrespondence

/-! # Matched changes in the Weil isomorphism and the genuine character -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality CoveredLGroup
open scoped Classical _root_.CategoryTheory.MonObj

universe u v w r s

/-- The two changes of auxiliary data in Remark 6.4.5, with one ordinary
parameter of the abelianization accounting for both. -/
def LeviMatchedStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R : Type v} [Finite R] (D : CoverDatum F K T R) (P : D.TitsSystem)
    (a : M ⟶ T.toGrp), Continuous (leviQuotient a) → D.IsDoubleCover → D.CharacterFormulas →
    ∀ {W : Type w} [Group W] [TopologicalSpace W] (q : W →ₜ* (K ≃ₐ[F] K))
      (art : Subgroup W → W → Kˣ)
      (L : ordinaryCocycles (torusAction F K T) q →* (Lie.AffinePoints T.toGrp F →ₜ* ℂˣ))
      (C : ∀ p, GenuineCharacter D.inl ≃ ParameterClasses (P.cocycle p) q),
      P.IsCorrespondence q art L C →
    ∀ {B : Type r} {E : Type s} [Group B] [Group E] [TopologicalSpace B] [TopologicalSpace E]
      {S : GroupExtension B E W} {N : Type u} [AddCommGroup N]
      {υ : Representation ℤ (K ≃ₐ[F] K) N} (A : DualExtension υ q S)
      (f : Representation.IntertwiningMap υ (torusAction F K T)) (p : D.Gauge),
      let Ch := {χ : R → Kˣ → ℂˣ // D.IsChi χ ∧ D.IsContinuous χ}
      let t := adjointCocycle f (P.cocycle p)
      ∀ (H : Ch → D.WeilChoice q) (τ : Ch → (E ≃ₜ* CoveredLGroup A t)),
      let r := fun k : Ch => (H k).chiParameter art p k.val
      (∀ k x, (τ k x).val = κ A (analyticPull f (r k (S.rightHom x))) * x) →
      ∃ (θ : Ch → GenuineCharacter D.inl) (χ : Ch → GenuineCharacter (D.leviInl a)),
        (∀ k, D.HasChiCharacter k.val (θ k) ∧
          ∀ y, (χ k).val y = (θ k).val (D.leviToTorus a y)) ∧
        ∀ k l : Ch,
          let ζ := k.val / l.val
          D.IsZeta ζ ∧ D.IsContinuous ζ ∧
          ∃ (z : ordinaryCocycles (torusAction F K T) q)
            (c : ordinaryCocycles υ q) (δ : ReductivePoints F M →ₜ* ℂˣ),
            (∀ w, z.val w = r k w / r l w) ∧ D.HasZetaCharacter ζ (L z) ∧
            (H k = H l → D.ParameterFormulas q art → ∀ w, z.val w = (H l).product art ζ w) ∧
            (∀ w, c.val w = analyticPull f (z.val w)) ∧
            (∀ m, δ m = L z (leviQuotient a m)) ∧
            (∀ x, τ k x = τ l (κ A (c.val (S.rightHom x)) * x)) ∧
            ∀ y, (χ k).val y = (χ l).val y * δ (D.leviProjection a y)

end Langlands.Endoscopy.Cover
