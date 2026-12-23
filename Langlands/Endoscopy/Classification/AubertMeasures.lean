import Langlands.Endoscopy.Classification.AubertCounting
import Langlands.Endoscopy.Classification.AubertSource
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.RepresentedSubgroup

/-! # Orbital measures for strongly regular twisted elements -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open QuotientIntegration
open scoped PointInstances
universe b

variable {F : Type b} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

namespace OrbitalMeasures
variable (p : Regular α) (m : RegularModel α p.val)

theorem finite :
    Finite (LeftQuotient ((neutralPoints m.i).subgroupOf ((rationalTwist α).centralizer p.val))) := by
  obtain ⟨e⟩ := (schemeCentralizer G α p.val m.Z m.i m.represents).2.2
  exact Finite.of_injective e e.injective

include m in
theorem commutative (x y : (rationalTwist α).centralizer p.val) : x * y = y * x := by
  have := m.commutative
  have hr := (schemeCentralizer G α p.val m.Z m.i m.represents).1
  obtain ⟨a,ha⟩ := (show x.val ∈ (rationalPoints.map m.i).range by rw [hr]; exact x.property)
  obtain ⟨b,hb⟩ := (show y.val ∈ (rationalPoints.map m.i).range by rw [hr]; exact y.property)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm a b]

variable [IsAffineHom G.X.hom]

theorem closed : IsClosedSubgroup m.i := by
  obtain ⟨H,j,hj,hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α p.val).hom
  rw [← m.represents.isoOfIsRepresentedBy_hom_comp hj]
  exact (IsClosedSubgroup.of_iso _).comp hc

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem closed_range {H : GroupScheme (Spec (CommRingCat.of F))} (i : H ⟶ G)
    (hi : IsClosedSubgroup i) :
    IsClosed ((rationalPoints.map i).range : Set (rationalPoints G)) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsAffine H.X.left := isAffine_of_isAffineHom i.hom.hom.left
  exact (isClosedEmbedding_rationalPointMap F i.hom.hom).isClosed_range

omit [LocallyOfFiniteType G.X.hom] in
theorem neutral_closed : IsClosed (neutralPoints m.i : Set (rationalPoints G)) :=
  closed_range _ ((IdentityComponent.isClosedSubgroup_identityComponentι m.Z).comp (closed p m))

include m in
omit [LocallyOfFiniteType G.X.hom] in
theorem full_closed : IsClosed ((rationalTwist α).centralizer p.val : Set (rationalPoints G)) := by
  rw [← (schemeCentralizer G α p.val m.Z m.i m.represents).1]
  exact closed_range _ (closed p m)

variable (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

/-- The two Weil measures at a single point for the given neutral Haar measure. -/
def pair (dh : Measure (neutralPoints m.i)) [dh.IsHaarMeasure] :
    Counting.Pair dg (neutral_le p m) := by
  have := finite p m
  exact Counting.ofHaar (neutral_le p m) (neutral_closed p m)
    (full_closed p m) (commutative p m) dg dh

/-- Construct all the orbital measures starting with the neutral Haar measures. -/
def ofHaar (model : ∀ p : Regular α, RegularModel α p.val)
    (dh : ∀ p, Measure (neutralPoints (model p).i)) [∀ p, (dh p).IsHaarMeasure] :
    OrbitalMeasures α dg where
  model := model
  neutral p := (pair p (model p) dg (dh p)).neutral
  full p := (pair p (model p) dg (dh p)).full
  components p := (pair p (model p) dg (dh p)).components

/-- Choose a model and neutral Haar measure at every strongly regular point. -/
def choose (α : G ≅ G) : OrbitalMeasures α dg := by
  let model (p : Regular α) := p.property.some
  let _ (p : Regular α) : LocallyCompactSpace (neutralPoints (model p).i) :=
    (neutral_closed p (model p)).locallyCompactSpace
  exact ofHaar dg model (fun _ => Measure.haar)

end OrbitalMeasures
end Langlands.Endoscopy.Classification.PrincipalCuts
