import Langlands.Endoscopy.Cover.Levi.Reduction
import Langlands.Endoscopy.Cover.Levi.Points
import Langlands.Endoscopy.Cover.Levi.WeilTwist
import Langlands.Endoscopy.Cover.AdmissibleCharacter

/-! # Comparing Weyl-orbit and central-weight presentations of the Levi cover -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality CoveredLGroup
open scoped Classical _root_.CategoryTheory.MonObj

universe u v w l r s d

set_option maxHeartbeats 500000 in
/-- The two comparisons of Definition 6.4.1 after Fact 6.1.7(2).
A single matched pair of genuine characters determines the point comparison.
The dual comparison uses the pulled-back gauge, then an arbitrary gauge. -/
def LeviWeightComparisonStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type v} {J : Type w} [Finite I] [Finite J]
    (D : CoverDatum F K T I) (E : CoverDatum F K T J),
    (D.IsDoubleCover → E.IsDoubleCover →
    ∀ (θ : GenuineCharacter D.inl) (φ : GenuineCharacter E.inl),
      let compatible := fun g : D.DoubleCover ≃ₜ* E.DoubleCover =>
        ∀ x, E.projection (g x) = D.projection x ∧ φ.val (g x) = θ.val x
      ((∀ x y, D.projection x = E.projection y → θ.val x ^ 2 = φ.val y ^ 2) ↔ ∃! g, compatible g) ∧
      ∀ g, compatible g → (∀ z, g (D.inl z) = E.inl z) ∧
      ∀ {M : GroupScheme (Spec (CommRingCat.of F))} (a : M ⟶ T.toGrp),
        ∃ e : D.LeviCover a ≃ₜ* E.LeviCover a,
          (∀ x y, e x = y ↔ D.leviProjection a x = E.leviProjection a y ∧
            θ.val (D.leviToTorus a x) = φ.val (E.leviToTorus a y)) ∧
          (∀ x, E.leviToTorus a (e x) = g (D.leviToTorus a x)) ∧
          (∀ z, e (D.leviInl a z) = E.leviInl a z) ∧
          (∀ k, e (D.leviKerLift a k) = E.leviKerLift a k) ∧
          ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type l} [Finite R]
            (B : CoverDatum F K S R) (j : S.toGrp ⟶ M) (b : B.DoubleCover →* D.DoubleCover)
            (hb : D.projection.comp b = (leviQuotient a).comp ((leviInclusion j).comp B.projection)),
            ∃ hb', ∀ x, e (D.leviLift a B j b hb x) = E.leviLift a B j (g.toMonoidHom.comp b) hb' x) ∧
    ∀ [FiniteDimensional F K] [IsGalois F K]
      (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet), D.IsReduction E (𝟙 T) π →
    ∀ (P : D.TitsSystem) (Q : E.TitsSystem) (c : E.Gauge) (p : D.Gauge),
    let p₀ := π.pullGauge c
    ∀ {W : Type r} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[F] K))
      {H : Type s} {G : Type d} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
      [IsTopologicalGroup H] [IsTopologicalGroup G] {X : GroupExtension H G W}
      {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
      (A : DualExtension υ q X) (f : Representation.IntertwiningMap υ (torusAction F K T)),
    let t := adjointCocycle f (P.cocycle p)
    let t' := adjointCocycle f (Q.cocycle c)
    let i := A.center.comp (analyticPull f)
    let shift := fun w => i (D.gaugeChange p₀ p (q w))
    ∃ e : CoveredLGroup A t' ≃ₜ* CoveredLGroup A t,
      (∀ x, (e x).val = X.inl (shift (projection A t' x)) * x.val) ∧
      (∀ x, projection A t (e x) = projection A t' x) ∧
      (∀ h, e (inl A t' h) = inl A t h) ∧
      (p = p₀ → ∀ x, (e x).val = x.val) ∧
      ∀ (art : Subgroup W → W → Kˣ), Function.Surjective q →
      D.IsArtinFamily q art → E.IsArtinFamily q art →
      ∀ (χ : I → Kˣ → ℂˣ) (β : J → Kˣ → ℂˣ), D.IsChi χ → D.IsContinuous χ →
      E.IsChi β → E.IsContinuous β →
      (∃ (U : D.WeilChoice q) (V : E.WeilChoice q) (z : AnalyticDual (torusAction F K T)),
        ∀ w, U.chiParameter art p₀ χ w = z * V.chiParameter art c β w * (q w • z⁻¹)) →
      ∀ (U : D.WeilChoice q) (V : E.WeilChoice q),
        ∃ (τ : G ≃ₜ* CoveredLGroup A t) (τ' : G ≃ₜ* CoveredLGroup A t')
          (z : AnalyticDual (torusAction F K T)),
          (∀ x, (τ x).val = X.inl (i (U.chiParameter art p χ (X.rightHom x))) * x) ∧
          (∀ x, (τ' x).val = X.inl (i (V.chiParameter art c β (X.rightHom x))) * x) ∧
          ∀ x, let h := inl A t (i z)
               τ x = h * e (τ' x) * h⁻¹

end Langlands.Endoscopy.Cover
