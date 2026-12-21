import Langlands.Endoscopy.Weighted.FacetInclusion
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

local notation "K" => SeparableClosure F

/-- Geometric conjugation changes the witness of the toral orbit condition. -/
theorem Chart.onOrbit_rechart_iff (g : GeometricLie.Points K C.G)
    (X : ToralPoint D B.tameField) (y : RationalLie.Space C.G) :
    (C.rechart g).OnOrbit X y ↔ C.OnOrbit X y := by
  constructor
  · rintro ⟨a, ha⟩
    change GeometricLie.Points K C.G at a
    refine ⟨a * g, ?_⟩
    rw [map_mul, Module.End.mul_apply]
    exact ha
  · rintro ⟨a, ha⟩
    refine ⟨a * g⁻¹, ?_⟩
    change adjoint C.G K (a * g⁻¹) ((C.rechart g).expand _) = _
    rw [rechart_expand, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]
    exact ha

namespace GradeEmbedding

variable {f : C.Coordinates} {b : L.Coordinates} {n : rationalPoints C.G}
    {τ : s.grade z d →+ t.grade v d}

/-- The grade embedding lifts to the two lattices. -/
def lift (H : GradeEmbedding f b j n τ) (X : b.lattice z d) : f.lattice v d :=
  ⟨n⁻¹ • Lie.targetMapLinear j F X.val, (H.lattice X.val).mpr X.property⟩

theorem reduce_lift (H : GradeEmbedding f b j n τ) (hd : (f.leading v d).range ≤ t.grade v d)
    (hb : (b.leading z d).range ≤ s.grade z d) (X : b.lattice z d) :
    f.reduce v d t hd (H.lift X) = τ (b.reduce z d s hb X) :=
  Subtype.ext (H.leading X (b.reduce z d s hb X) rfl)

open scoped Classical in
theorem pullback (H : GradeEmbedding f b j n τ) (hd : (f.leading v d).range ≤ t.grade v d)
    (hb : (b.leading z d).range ≤ s.grade z d) (φ : t.grade v d → ℂ) (X : RationalLie.Space L.G) :
    (if hx : n⁻¹ • Lie.targetMapLinear j F X ∈ f.lattice v d then
      φ (f.reduce v d t hd ⟨_, hx⟩) else 0) =
    (if hx : X ∈ b.lattice z d then (φ ∘ τ) (b.reduce z d s hb ⟨X, hx⟩) else 0) := by
  by_cases hx : X ∈ b.lattice z d
  · rw [dite_eq_left hx, dite_eq_left ((H.lattice X).mpr hx)]
    exact congrArg φ (H.reduce_lift hd hb ⟨X, hx⟩)
  · rw [dite_eq_right hx, dite_eq_right (mt (H.lattice X).mp hx)]

/-- First insert the subgroup coordinates in the changed chart, then use
its grade map to the original chart. -/
theorem restrict {g : GeometricLie.Points K C.G} {a : (C.rechart g).Coordinates}
    {σ : q.grade z d →+ t.grade v d} (H : GradeEmbedding f a (𝟙 C.G) n σ)
    (ha : a.Restricts b h j) (hq : q.Restricts s h) :
    GradeEmbedding f b j n (σ.comp (hq.includeGrade z d)) := by
  have hid (Y : RationalLie.Space C.G) : Lie.targetMapLinear (𝟙 C.G) F Y = Y := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact Category.comp_id _
  have hl (X : RationalLie.Space L.G) :
      n⁻¹ • Lie.targetMapLinear j F X ∈ f.lattice v d ↔ X ∈ b.lattice z d := by
    have he := H.lattice (Lie.targetMapLinear j F X)
    exact (congrArg (fun u : RationalLie.Space C.G => n⁻¹ • u ∈ f.lattice v d)
      (hid (Lie.targetMapLinear j F X))).symm.to_iff.trans (he.trans (ha.lattice z d X))
  refine ⟨hl, ?_⟩
  · intro X x hx
    let Y : a.lattice z d := ⟨Lie.targetMapLinear j F X.val, (ha.lattice z d _).mpr X.property⟩
    have hy : a.leading z d Y = (hq.includeGrade z d x).val := by
      exact (ha.leading z d X).trans (by rw [hx]; rfl)
    refine Eq.trans ?_ (H.leading Y _ hy)
    exact congrArg (f.leading v d) (Subtype.ext (congrArg (fun u : RationalLie.Space C.G => n⁻¹ • u)
      (hid Y.val).symm))

end GradeEmbedding

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {L' : Chart S Q} {j' : L'.G ⟶ E.G} {w : Words W} {e e' N : ℕ}

namespace CommonFacets

/-- One injective grade map realized by the two rational moves. -/
structure Embeds (Z : CommonFacets C E w t e) (Y : CommonFacets L L' w s e')
    (j : L.G ⟶ C.G) (j' : L'.G ⟶ E.G) (n : rationalPoints C.G) (n' : rationalPoints E.G)
    (τ : s.grade z d →+ t.grade v d) : Prop where
  injective : Function.Injective τ
  left : GradeEmbedding Z.f Y.f j n τ
  right : GradeEmbedding Z.g Y.g j' n' τ

/-- The comparison of two classes is detected after both moves. -/
theorem Embeds.compare_iff {Z : CommonFacets C E w t e} {Y : CommonFacets L L' w s e'}
    {n : rationalPoints C.G} {n' : rationalPoints E.G} {τ : s.grade z d →+ t.grade v d}
    (H : Z.Embeds Y j j' n n' τ) (hv : t.Position v) (hz : s.Position z)
    (X : Y.f.lattice z d) (X' : Y.g.lattice z d) :
    Z.compareQuotient v d hv (QuotientAddGroup.mk (H.left.lift X)) =
      QuotientAddGroup.mk (H.right.lift X') ↔
    Y.compareQuotient z d hz (QuotientAddGroup.mk X) = QuotientAddGroup.mk X' := by
  rw [Z.compare_mk_iff, Y.compare_mk_iff,
    H.left.reduce_lift _ ((Y.model z hz).left.range_eq d).le,
    H.right.reduce_lift _ ((Y.model z hz).right.range_eq d).le]
  exact H.injective.eq_iff

/-- Rebuild the common model for the changed charts, keeping the ambient
normalization. Both specified subgroup charts change compatibly. -/
theorem rechart (Z : CommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j')
    {g : GeometricLie.Points (SeparableClosure F) L.G}
    {g' : GeometricLie.Points (SeparableClosure F') L'.G}
    (hg : L.PairedTransporters L' g g') (hR : FacetRechartStatement.{i,x,y,r,u,u'})
    (hD : DescentStatement.{i,x,y,r,u}) (hD' : DescentStatement.{i,x,y,r,u'})
    (hW : WeightImageStatement.{i,x,y,r,u})
    (hB : DenominatorStatement.{i,x,y,r,u}) (hB' : DenominatorStatement.{i,x,y,r,u'})
    (hM : CommonModelStatement.{i,x,y,r,u,u'}) :
    ∃ (q : Transport R k) (e' : ℕ),
      Nonempty (CommonFacets (C.rechart (g ≫ j.hom.hom)) (E.rechart (g' ≫ j'.hom.hom)) w q e') ∧
      (C.rechart (g ≫ j.hom.hom)).Restricts (L.rechart g) h j ∧
      (E.rechart (g' ≫ j'.hom.hom)).Restricts (L'.rechart g') h j' ∧
      ∀ τ, (t.weight τ).symm.trans (q.weight τ) ∈ leviWeyl D S := by
  obtain ⟨q, hc, he, hw⟩ := hR hp hr w t Z.norm Z.norm' Z.real Z.real' h j j' hj hj' g g' hg
  obtain ⟨e', hZ⟩ := of_charts hD hD' hW hB hB' hM hp hr
    (Z.norm.rechart _) (Z.norm'.rechart _) hc he
  exact ⟨q, e', hZ, hj.rechart g, hj'.rechart g', hw⟩

/-- At corresponding positions, compose the common change of chart with
the grade inclusion for the changed subgroup charts. -/
theorem across (Z : CommonFacets C E w t e)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hj : C.Restricts L h j) (hj' : E.Restricts L' h j')
    {g : GeometricLie.Points (SeparableClosure F) L.G}
    {g' : GeometricLie.Points (SeparableClosure F') L'.G}
    (hg : L.PairedTransporters L' g g') (hA : FacetAcrossStatement.{i,x,y,r,u,u'})
    {Z' : CommonFacets (C.rechart (g ≫ j.hom.hom)) (E.rechart (g' ≫ j'.hom.hom)) w q e'}
    {Y : CommonFacets (L.rechart g) (L'.rechart g') w s e'} (H : Z'.Restricts Y h j j')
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

end CommonFacets
end Langlands.Endoscopy.Weighted.Facet
