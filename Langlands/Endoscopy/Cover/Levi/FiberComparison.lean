import Langlands.Endoscopy.Cover.Levi.Points

/-! # The two fibre products for a maximal torus in a twisted Levi -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupTheory
open scoped _root_.CategoryTheory.MonObj

universe u v w r s

/-- Remark 6.4.6. Transfer the product over the torus to the product over
the abelianization, given the relative lift and the Baer quotient map. -/
def LeviFiberComparisonStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    {M : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {I : Type v} {J : Type w} {R : Type r} {B : Type s}
    [Finite I] [Finite J] [Finite R] [Finite B]
    (U : CoverDatum F K S I) (C : CoverDatum F K S J)
    (V : CoverDatum F K S R) (D : CoverDatum F K T B)
    (j : S.toGrp ⟶ M) (a : M ⟶ T.toGrp),
    U.IsDoubleCover → C.IsDoubleCover → V.IsDoubleCover → D.IsDoubleCover →
    let b := (leviQuotient a).comp (leviInclusion j)
    Continuous b →
    ∀ (g : C.DoubleCover →ₜ* D.DoubleCover), g.toMonoidHom.comp C.inl = D.inl →
    ∀ h : D.projection.comp g.toMonoidHom = b.comp C.projection,
    let X := Pullback U.projection C.projection
    let Y := Pullback (b.comp U.projection) D.projection
    let l := D.leviLift a C j g.toMonoidHom h
    ∀ (m : X →ₜ* V.DoubleCover), IsOpenQuotientMap m →
    (∀ x, V.projection (m x) = U.projection x.val.1) →
    (∀ x z w, x.val = (U.inl z, C.inl w) → m x = V.inl (z * w)) →
    ∃ (e : X ≃ₜ* Y) (i : rootsOfUnity 2 ℂ × rootsOfUnity 2 ℂ →* Y)
      (n : Y →ₜ* V.DoubleCover),
      (∀ x, (e x).val = (x.val.1, g x.val.2) ∧
        (e x).val.2 = D.leviToTorus a (l x.val.2)) ∧
      (∀ z w, (i (z,w)).val = (U.inl z, D.inl w)) ∧
      TopologicalGroup.IsSES i
        (U.projection.comp (pullbackFst (b.comp U.projection) D.projection)) ∧
      (∀ x, n (e x) = m x) ∧ IsOpenQuotientMap n ∧
      (∀ y, V.projection (n y) = U.projection y.val.1) ∧
      (∀ z w, n (i (z,w)) = V.inl (z * w)) ∧
      (∀ y, n y = 1 ↔ ∃ z, y = i (z,z)) ∧
      (∃! d : GenuineCharacter V.inl ≃
        {φ : Y →ₜ* ℂˣ // ∀ z w, φ (i (z,w)) = (z : ℂˣ) * (w : ℂˣ)},
        ∀ θ y, (d θ).val y = θ.val (n y)) ∧
      ∀ χ : GenuineCharacter D.inl,
        ∃! d : GenuineCharacter V.inl ≃ GenuineCharacter U.inl,
          ∀ θ y, θ.val (n y) = (d θ).val y.val.1 * χ.val y.val.2

end Langlands.Endoscopy.Cover
