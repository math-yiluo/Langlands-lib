import Langlands.Endoscopy.Weighted.RelativePicardDegree
import Langlands.Endoscopy.Weighted.InducedTruncationLattice

/-! # Relative degree in the lattice of an induced row -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Nonstandard CentralProjection ToralMonodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u

namespace CenterPresentation.Realization
variable {I X W F V : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup X] [AddCommGroup W]
  [Module ℚ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : LeviSpaces I V} {P : CenterPresentation I X W}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (R : P.Realization G) (L : I) (f : F ≃ₗᵢ[ℝ] (G.relative L))
  {A : AddSubgroup W} (ha : A.Commensurable (P.lattice L))

private def rowVector (a : A) : F :=
  f.symm ⟨R.embed a.val, by
    rw [← R.span_embed L A ha]
    exact Submodule.subset_span ⟨_,a.property,rfl⟩⟩

private theorem rowVector_apply (a : A) :
    (f (R.rowVector L f ha a)).val = R.embed a.val := by
  rw [rowVector, LinearIsometryEquiv.apply_symm_apply]

private theorem rowVector_mem (a : A) : R.rowVector L f ha a ∈ R.inRow L f A :=
  ⟨a.val, a.property, (R.rowVector_apply L f ha a).symm⟩

/-- The additive identification of the projected lattice with its pullback
in the coordinates of the row. -/
def rowEquiv : A ≃+ (R.inRow L f A).toAddSubgroup where
  toFun a := ⟨R.rowVector L f ha a, R.rowVector_mem L f ha a⟩
  invFun v := ⟨v.property.choose, v.property.choose_spec.1⟩
  left_inv a := by
    apply Subtype.ext
    apply R.embed_injective
    exact (R.rowVector_mem L f ha a).choose_spec.2.trans (R.rowVector_apply L f ha a)
  right_inv v := by
    apply Subtype.ext
    apply f.injective
    apply Subtype.ext
    exact (R.rowVector_apply L f ha _).trans v.property.choose_spec.2
  map_add' a b := by
    apply Subtype.ext
    apply f.injective
    apply Subtype.ext
    change (f (R.rowVector L f ha (a+b))).val = (f (R.rowVector L f ha a + R.rowVector L f ha b)).val
    rw [map_add, Submodule.coe_add, rowVector_apply, rowVector_apply, rowVector_apply,
      AddSubgroup.coe_add, map_add]

theorem rowEquiv_apply (a : A) :
    (f (R.rowEquiv L f ha a).val).val = R.embed a.val := R.rowVector_apply L f ha a

/-- Read the height translation law in the common space. -/
theorem eq_add_rowEquiv (u v : (R.inRow L f A).toAddSubgroup) (a : A) :
    u = v + R.rowEquiv L f ha a ↔ (f u.val).val = (f v.val).val + R.embed a.val := by
  rw [← R.rowEquiv_apply L f ha a, ← Submodule.coe_add, ← map_add]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext (f.injective (Subtype.ext h))⟩

end CenterPresentation.Realization

namespace RelativeDegree
open scoped CategoryTheory.MonObj
variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W] [Module ℚ W]
  {D : BasedDatum} {Γ : Type*} [Group Γ] (m : Γ →* D.datum.Aut)
  {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)
  (he : centerRelations D m ∅ = E.equations) (L : I)
  {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] (f : componentGroup k G ≃* Multiplicative (Classes m))
  {A F V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {U : LeviSpaces I V} {P' : CenterPresentation I A W} (R : P'.Realization U)
  (s : F ≃ₗᵢ[ℝ] (U.relative L)) (ha : (P.saturatedImage L).Commensurable (P'.lattice L))

/-- The homomorphism used for the integral height in row coordinates. -/
def rowValue : points m L G f P →* Multiplicative ↥(R.inRow L s (P.saturatedImage L)).toAddSubgroup :=
  (R.rowEquiv L s ha).toMultiplicative.toMonoidHom.comp (value m E he L G f)

theorem rowValue_apply (z : points m L G f P) (y : D.Y)
    (hy : project m y = (f (componentProjection k G z.val)).toAdd) :
    (s (rowValue m E he L G f R s ha z).toAdd.val).val = R.embed (P.q y) := by
  refine (R.rowEquiv_apply L s ha (value m E he L G f z).toAdd).trans ?_
  rw [value_apply, ← hy, projected_apply]

/-- To construct the restriction it suffices to check height translation
on representatives in the cocharacter lattice, in the common space. -/
theorem rowRestriction {X Y : Type*} [MulAction (points m L G f P) X]
    [MulAction (geometricPoints k (degreeGroup G m)) Y] (j : Y → X)
    (t : X → ↥(R.inRow L s (P.saturatedImage L)).toAddSubgroup)
    (hj : Function.Injective j) (hact : ∀ g y, j (g • y) = inclusion m E he L G f g • j y)
    (ht : ∀ (p : points m L G f P) (x : X) (y : D.Y), y ∈ latticeSaturation (P.relations L) →
      project m y = (f (componentProjection k G p.val)).toAdd →
      (s (t (p • x)).val).val = (s (t x).val).val + R.embed (P.q y)) :
    DegreeFibre.Restriction (inclusion m E he L G f) (rowValue m E he L G f R s ha) j t := by
  apply restriction m E he L G f (R.rowEquiv L s ha) j t hj hact
  intro p x
  obtain ⟨y,hy,hc⟩ := (mem_points m L G f p.val).mp p.property
  rw [R.eq_add_rowEquiv L s ha, value_apply, ← hc, projected_apply]
  exact ht p x y hy hc

end RelativeDegree
end Langlands.Endoscopy.Weighted
