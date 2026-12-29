import Langlands.Endoscopy.Weighted.RowPicardDegree

/-! # The row lattice inside the full degree lattice of the Picard action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RelativeDegree
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme GaloisPoint GaloisPointComparison IdentityComponent
open Nonstandard CentralProjection ToralMonodromy
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000
universe u

variable {D : BasedDatum} {Δ : Type*} [Group Δ] (m : Δ →* D.datum.Aut)
  {k : Type u} [Field k] (G : CommGroupScheme (Spec (.of k)))
  [LocallyOfFiniteType G.X.hom] (f : componentGroup k G ≃* Multiplicative (Classes m))

/-- The full integral degree, without a condition at the Levi. -/
def fullValue : geometricPoints k G →* Multiplicative (Module.Dual ℤ (fixedWeights m)) :=
  (degree m).toAddMonoidHom.toMultiplicative.comp (f.toMonoidHom.comp (componentProjection k G))

theorem fullValue_apply (g : geometricPoints k G) : (fullValue m G f g).toAdd =
    degree m (f (componentProjection k G g)).toAdd := rfl

theorem fullValue_onto : Function.Surjective (fullValue m G f) := by
  intro d
  obtain ⟨c,hc⟩ := degree_surjective m d.toAdd
  obtain ⟨g,hg⟩ := (pointComponents k G).1 (f.symm (Multiplicative.ofAdd c))
  refine ⟨g, Multiplicative.toAdd.injective ?_⟩
  rw [fullValue_apply, hg, f.apply_symm_apply]
  exact hc

/-- The full group of geometric points can be used to present a truncation
on which the degree-zero group acts. -/
theorem fullRestriction {X Y : Type*} [MulAction (geometricPoints k G) X]
    [MulAction (geometricPoints k (degreeGroup G m)) Y] (j : Y → X)
    (t : X → Module.Dual ℤ (fixedWeights m)) (hj : Function.Injective j)
    (ha : ∀ g y, j (g • y) = ComponentPower.points G (degreeOrder m) g • j y)
    (ht : ∀ (p : geometricPoints k G) (x : X) (y : D.Y),
      project m y = (f (componentProjection k G p)).toAdd →
      t (p • x) = t x + degree m (project m y)) :
    DegreeFibre.Restriction (ComponentPower.points G (degreeOrder m)) (fullValue m G f) j t where
  mono := ComponentPower.points_injective G (degreeOrder m)
  onto := fullValue_onto m G f
  kernel p := by
    rw [mem_degreeGroup G m f]
    exact ⟨fun h => Multiplicative.toAdd.injective h, fun h => congrArg Multiplicative.toAdd h⟩
  embedding := hj
  equivariant := ha
  height p x := by
    obtain ⟨y,hy⟩ := project_surjective m (f (componentProjection k G p)).toAdd
    rw [ht p x y hy, hy, fullValue_apply]

variable {I W : Type*} [PartialOrder I] [OrderBot I] [AddCommGroup W] [Module ℚ W]
  {P : CenterPresentation I D.Y W} (E : P.EllipticRelations)
  (he : centerRelations D m ∅ = E.equations) (L : I)

include he in
private theorem equal_degree (y z : D.Y) : degree m (project m y) = degree m (project m z) ↔
    P.q y = P.q z ∧ y - z ∈ latticeSaturation (P.relations L) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, degree_zero_iff m E he,
    ← P.ker_inf_saturation L, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

omit [Module ℚ W] in
private theorem lift_exists (a : P.saturatedImage L) :
    ∃ y ∈ latticeSaturation (P.relations L), P.q y = a.val := a.property

/-- The degree of a lift in the saturation, as an element of the full lattice. -/
private def lifted (P : CenterPresentation I D.Y W) (a : P.saturatedImage L) :=
  degree m (project m (lift_exists L a).choose)

include he in
private theorem lifted_iff (a : P.saturatedImage L) (y : D.Y) :
    degree m (project m y) = lifted m L P a ↔
      y ∈ latticeSaturation (P.relations L) ∧ P.q y = a.val := by
  obtain ⟨hz,hq⟩ := (lift_exists L a).choose_spec
  rw [lifted, equal_degree m E he L, hq]
  exact ⟨fun ⟨h,h'⟩ => ⟨by simpa using (latticeSaturation (P.relations L)).add_mem h' hz,h⟩,
    fun ⟨h,h'⟩ => ⟨h',(latticeSaturation (P.relations L)).sub_mem h hz⟩⟩

/-- Include a projected saturated lattice in the full integral degree lattice. -/
def toFull : P.saturatedImage L →+ Module.Dual ℤ (fixedWeights m) where
  toFun := lifted m L P
  map_zero' := by
    symm
    simpa using (lifted_iff m E he L 0 0).mpr ⟨AddSubgroup.zero_mem _,map_zero _⟩
  map_add' a b := by
    symm
    obtain ⟨ya,ha,ha'⟩ := lift_exists L a
    obtain ⟨yb,hb,hb'⟩ := lift_exists L b
    rw [← (lifted_iff m E he L a ya).mpr ⟨ha,ha'⟩, ← (lifted_iff m E he L b yb).mpr ⟨hb,hb'⟩,
      ← map_add, ← map_add, lifted_iff m E he L]
    exact ⟨AddSubgroup.add_mem _ ha hb, by rw [map_add, ha', hb']; rfl⟩

theorem toFull_iff (a : P.saturatedImage L) (y : D.Y) :
    degree m (project m y) = toFull m E he L a ↔
      y ∈ latticeSaturation (P.relations L) ∧ P.q y = a.val := lifted_iff m E he L a y

theorem toFull_injective : Function.Injective (toFull m E he L) := by
  intro a b h
  obtain ⟨y,hy,hq⟩ := lift_exists L a
  have h' := ((toFull_iff m E he L a y).mpr ⟨hy,hq⟩).trans h
  exact Subtype.ext (hq.symm.trans ((toFull_iff m E he L b y).mp h').2)

theorem fullValue_eq (g : points m L G f P) : (fullValue m G f g.val).toAdd =
    toFull m E he L (value m E he L G f g).toAdd := by
  obtain ⟨y,hy,hq⟩ := (mem_points m L G f g.val).mp g.property
  rw [fullValue_apply, ← hq, toFull_iff]
  exact ⟨hy, by rw [value_apply, ← hq, projected_apply]⟩

theorem fullValue_mem (g : geometricPoints k G) :
    (fullValue m G f g).toAdd ∈ (toFull m E he L).range ↔ g ∈ points m L G f P := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨y,hy⟩ := project_surjective m (f (componentProjection k G g)).toAdd
    rw [fullValue_apply, ← hy] at ha
    exact (mem_points m L G f g).mpr ⟨y, ((toFull_iff m E he L a y).mp ha.symm).1, hy⟩
  · intro hg
    exact ⟨_, (fullValue_eq m G f E he L ⟨g,hg⟩).symm⟩

end Langlands.Endoscopy.Weighted.RelativeDegree
