import Langlands.Endoscopy.Weighted.FacetChange
import Langlands.Endoscopy.Weighted.FacetTameInclusion
import Langlands.Endoscopy.Weighted.FacetAcross

/-! # Subgroup comparison after a paired change of torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {L : Chart S P} {h : S ⊆ R} {j : L.G ⟶ C.G}
  {t q : Transport R k} {s : Transport S k} {v z : ToralPoint D ℚ} {d : ℚ}

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {L' : Chart S Q} {j' : L'.G ⟶ E.G} {w : Words W} {e e' N : ℕ}

namespace TameCommonFacets

/-- One injective grade map realized by the two rational moves. -/
structure Embeds (Z : TameCommonFacets C E w t e) (Y : TameCommonFacets L L' w s e')
    (j : L.G ⟶ C.G) (j' : L'.G ⟶ E.G) (n : rationalPoints C.G) (n' : rationalPoints E.G)
    (τ : s.grade z d →+ t.grade v d) : Prop where
  injective : Function.Injective τ
  left : GradeEmbedding Z.f Y.f j n τ
  right : GradeEmbedding Z.g Y.g j' n' τ

/-- The comparison of two classes is detected after both moves. -/
theorem Embeds.compare_iff {Z : TameCommonFacets C E w t e} {Y : TameCommonFacets L L' w s e'}
    {n : rationalPoints C.G} {n' : rationalPoints E.G} {τ : s.grade z d →+ t.grade v d}
    (H : Z.Embeds Y j j' n n' τ) (hv : t.Position v) (hz : s.Position z)
    (X : Y.f.lattice z d) (X' : Y.g.lattice z d) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk (H.left.lift X)) =
      QuotientAddGroup.mk (H.right.lift X') ↔
    Y.compareQuotient z d hz (QuotientAddGroup.mk X) = QuotientAddGroup.mk X' := by
  rw [Z.compare_mk_iff, Y.compare_mk_iff,
    H.left.reduce_lift _ (Y.left_range z d hz).le,
    H.right.reduce_lift _ (Y.right_range z d hz).le]
  exact H.injective.eq_iff

/-- Rebuild the common model for the changed charts, keeping the ambient
normalization. Both specified subgroup charts change compatibly. -/
theorem rechart (Z : TameCommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j')
    {g : GeometricLie.Points (SeparableClosure F) L.G}
    {g' : GeometricLie.Points (SeparableClosure F') L'.G}
    (hg : L.PairedTransporters L' g g') (hR : FacetRechartStatement.{i,x,y,r,u,u'})
    (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hW : WeightImageStatement.{i,x,y,r,u})
    (hB : DenominatorStatement.{i,x,y,r,u}) (hB' : DenominatorStatement.{i,x,y,r,u'})
    (hM : TameCommonModelStatement.{i,x,y,r,u,u'}) :
    ∃ (q : Transport R k) (e' : ℕ),
      Nonempty (TameCommonFacets (C.rechart (g ≫ j.hom.hom)) (E.rechart (g' ≫ j'.hom.hom)) w q e') ∧
      (C.rechart (g ≫ j.hom.hom)).Restricts (L.rechart g) h j ∧
      (E.rechart (g' ≫ j'.hom.hom)).Restricts (L'.rechart g') h j' ∧
      ∀ τ, (t.weight τ).symm.trans (q.weight τ) ∈ leviWeyl D S := by
  obtain ⟨q, hc, he, hw⟩ := hR hp hr w t Z.norm Z.norm' Z.real Z.real' h j j' hj hj' g g' hg
  obtain ⟨e', hZ⟩ := of_charts hD hD' hW hB hB' hM hp hr
    (Z.norm.rechart _) (Z.norm'.rechart _) hc he
  exact ⟨q, e', hZ, hj.rechart g, hj'.rechart g', hw⟩

/-- At corresponding positions, compose the common change of chart with
the grade inclusion for the changed subgroup charts. -/
theorem across (Z : TameCommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j')
    {g : GeometricLie.Points (SeparableClosure F) L.G}
    {g' : GeometricLie.Points (SeparableClosure F') L'.G}
    (hg : L.PairedTransporters L' g g') (hA : FacetAcrossStatement.{i,x,y,r,u,u'})
    {Z' : TameCommonFacets (C.rechart (g ≫ j.hom.hom)) (E.rechart (g' ≫ j'.hom.hom)) w q e'}
    {Y : TameCommonFacets (L.rechart g) (L'.rechart g') w s e'} (H : Z'.Restricts Y h j j')
    (hv : t.Admissible v d) (hz : q.Admissible z d)
    (hm : ∃ n, C.CarriesTo (g ≫ j.hom.hom) v z n) :
    ∃ (τ : s.grade z d →+ t.grade v d) (n : rationalPoints C.G) (n' : rationalPoints E.G),
      C.CarriesTo (g ≫ j.hom.hom) v z n ∧ E.CarriesTo (g' ≫ j'.hom.hom) v z n' ∧
      Z.Embeds Y j j' n n' τ := by
  obtain ⟨σ, n, n', hn, hn', hf, hb⟩ := hA hp hr w t Z.norm Z.norm' Z.real Z.real'
    h j j' hj hj' g g' hg q Z'.real Z'.real' Z.f Z.g Z'.f Z'.g v z d hv hz hm
  exact ⟨σ.toAddMonoidHom.comp (H.transport.includeGrade z d), n, n', hn, hn',
    σ.injective.comp (H.transport.include_injective z d),
    hf.restrict H.left H.transport, hb.restrict H.right H.transport⟩

end TameCommonFacets
end Langlands.Endoscopy.Weighted.Facet
