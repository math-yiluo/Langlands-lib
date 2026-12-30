import Langlands.Endoscopy.Cover.Levi.Points

/-! # Topology and functoriality of the pullback to the Levi -/

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupTheory
open scoped _root_.CategoryTheory.MonObj

universe u v w

/-- Topological exactness of Definition 6.4.1(1) and the pullback step of
Lemma 6.4.2. The input to this step is a lift to the abelianized cover. -/
def LeviPointLawsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
    [TopologicalSpace K]
    {M : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive M)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus T.toGrp)
    {R : Type v} [Finite R] (D : CoverDatum F K T R) (_ : D.IsDoubleCover)
    (q : M ⟶ T.toGrp),
    Continuous (leviQuotient q) ∧
    IsTopologicalGroup (D.LeviCover q) ∧ T2Space (D.LeviCover q) ∧
    LocallyCompactSpace (D.LeviCover q) ∧
    TopologicalGroup.IsSES (D.leviInl q) (D.leviProjection q) ∧
    IsCoveringMap (D.leviProjection q) ∧
    (D.leviInl q).range ≤ Subgroup.center (D.LeviCover q) ∧
    Continuous (D.leviToTorus q) ∧ Continuous (D.leviKerLift q) ∧
    (∀ a, (D.leviInl q a).val = (D.inl a, 1)) ∧
    (∀ m, (D.leviKerLift q m).val = (1, m.val)) ∧
    ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus S.toGrp)
      {I : Type w} [Finite I] (C : CoverDatum F K S I) (_ : C.IsDoubleCover)
      (j : S.toGrp ⟶ M) (g : C.DoubleCover →ₜ* D.DoubleCover)
      (_ : g.toMonoidHom.comp C.inl = D.inl)
      (h : D.projection.comp g.toMonoidHom =
        (leviQuotient q).comp ((leviInclusion j).comp C.projection)),
      let l := D.leviLift q C j g.toMonoidHom h
      Continuous (leviInclusion j) ∧ Continuous l ∧ l.comp C.inl = D.leviInl q ∧
      (D.leviToTorus q).comp l = g.toMonoidHom ∧
      (D.leviProjection q).comp l = (leviInclusion j).comp C.projection ∧
      (Function.Injective (leviInclusion j) → Function.Injective l) ∧
      ∃! e : C.DoubleCover ≃ₜ* Pullback (D.leviProjection q) (leviInclusion j),
        ∀ x, (e x).val = (l x, C.projection x)

end Langlands.Endoscopy.Cover
