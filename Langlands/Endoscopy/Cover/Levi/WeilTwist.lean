import Langlands.Endoscopy.Cover.ChiParameter
import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.Cover.TorusSplitting

/-! # The Weil form of the covered Levi and changes of χ-data -/

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped Classical

universe u v w r s

/-- Kaletha, Corollary 6.2.2 and Fact 6.4.4, in a split ordinary dual extension.
The coefficient map is dual to the map on fundamental groups. -/
def LeviWeilTwistStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    [TopologicalSpace K] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {R : Type v} [Finite R] (D : CoverDatum F K T R) (P : D.TitsSystem)
    {W : Type w} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (_ : Function.Surjective q)
    (art : Subgroup W → W → Kˣ) (_ : D.IsArtinFamily q art)
    {B : Type r} {E : Type s} [Group B] [Group E] [TopologicalSpace B] [TopologicalSpace E]
    [IsTopologicalGroup B] [IsTopologicalGroup E] {S : GroupExtension B E W}
    {N : Type u} [AddCommGroup N] {υ : Representation ℤ (K ≃ₐ[F] K) N}
    (A : DualExtension υ q S) (f : Representation.IntertwiningMap υ (torusAction F K T)),
    let u := fun p => adjointCocycle f (P.cocycle p)
    let c := A.center.comp (analyticPull f)
    let Ch := {χ : R → Kˣ → ℂˣ // D.IsChi χ ∧ D.IsContinuous χ}
    Nonempty (D.WeilChoice q) ∧
    ∃ twist : ∀ p : D.Gauge, D.WeilChoice q → Ch → (E ≃ₜ* CoveredLGroup A (u p)),
      (∀ (p : D.Gauge) (H : D.WeilChoice q) (χ : Ch),
        let r := H.chiParameter art p χ.val
        (∀ w v, r w * (q w • r v) = r (w*v) * lCocycle (P.cocycle p) (q w, q v)) ∧
        (∀ x, (twist p H χ x).val = S.inl (c (r (S.rightHom x))) * x) ∧
        (∀ b, twist p H χ (S.inl b) = CoveredLGroup.inl A (u p) b) ∧
        ∀ x, CoveredLGroup.projection A (u p) (twist p H χ x) = S.rightHom x) ∧
      (∀ p p', ∃ e : CoveredLGroup A (u p) ≃ₜ* CoveredLGroup A (u p'),
        (∀ y, (e y).val = S.inl (c (D.gaugeChange p p' (q (S.rightHom y.val)))) * y.val) ∧
        ∀ H H' χ, ∃ z : AnalyticDual (torusAction F K T),
          let b := CoveredLGroup.inl A (u p') (c z)
          ∀ x, twist p' H' χ x = b * e (twist p H χ x) * b⁻¹) ∧
      ∀ p H (χ χ' : Ch) ζ, D.IsZeta ζ → D.IsContinuous ζ → χ'.val = χ.val * ζ →
        ∀ x, twist p H χ' x =
          CoveredLGroup.inl A (u p) (c (H.product art ζ (S.rightHom x))) * twist p H χ x

end Langlands.Endoscopy.Cover
