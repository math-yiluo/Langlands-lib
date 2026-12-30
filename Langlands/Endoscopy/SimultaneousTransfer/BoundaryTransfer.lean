import Langlands.Endoscopy.SimultaneousTransfer.NormSupport
import Langlands.Endoscopy.SimultaneousTransfer.ForwardDescent

/-! # Local transfer away from the boundary of the matched locus -/
noncomputable section
universe u v z
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- The open auxiliary projection admits compact lifts of compact sets. -/
theorem compact_lift (Y : StableSpace F) {K : Set (rationalPoints Y.H)} (hk : IsCompact K) :
    ∃ L : Set (rationalPoints Y.J), IsCompact L ∧ Y.E.project '' L = K := by
  choose V hv ha using fun y : rationalPoints Y.J => exists_compact_mem_nhds y
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover (fun y => Y.E.project '' interior (V y))
    (fun _ => Y.E.isOpenMap_project _ isOpen_interior) (by
      intro x _
      obtain ⟨y, rfl⟩ := Y.S.action.surjective x
      exact Set.mem_iUnion.mpr ⟨y, y, mem_interior_iff_mem_nhds.mpr (ha y), rfl⟩)
  refine ⟨(⋃ y ∈ s, V y) ∩ Y.E.project ⁻¹' K,
    (s.isCompact_biUnion (fun y _ => hv y)).inter_right (hk.isClosed.preimage Y.E.continuous_project),
    Set.Subset.antisymm (Set.image_subset_iff.mpr Set.inter_subset_right) ?_⟩
  intro x hx
  obtain ⟨y, hy, w, hw, he⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨w, ⟨Set.mem_iUnion₂.mpr ⟨y, hy, interior_subset hw⟩, by rwa [Set.mem_preimage, he]⟩, he⟩

/-- Lifting a compact family of projected strong classes gives compact row representatives. -/
theorem compactRows_of_projected [CharZero F] (f : X.tests.Test) {K : Set (rationalPoints Y.H)}
    (hk : IsCompact K) (hs : K ⊆ A.N.strongLocus)
    (meet : ∀ d : A.N.rows Y.E, A.rows.row d f ≠ 0 → ∃ y ∈ K, y ∈ Y.projectedClass d.val) :
    A.CompactRows f := by
  obtain ⟨L, hl, rfl⟩ := compact_lift Y hk
  have hm (y : L) : A.N.Strong (Y.E.project y.val) := hs ⟨_, y.property, rfl⟩
  let r : L → A.N.rows Y.E := fun y =>
    ⟨⟨y.val, Y.E.regular_of_strong A.N (hm y)⟩, hm y⟩
  have hr : Continuous r := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let : CompactSpace L := isCompact_iff_compactSpace.mp hl
  refine ⟨Set.range r, isCompact_range hr, ?_⟩
  intro d hd
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := meet d hd
  refine ⟨r ⟨y, hy⟩, Set.mem_range_self _, projectedClass_collision (A := A) ?_ he⟩
  exact ⟨y, ⟨1, TwistedSpace.conj_one _ _⟩, rfl⟩

namespace Parameters
variable {A} {T : Type z} [TopologicalSpace T] (C : A.Parameters T)

/-- Parameters attained on the frontier in the ambient rational target group. -/
def boundary : Set T := C.target.value '' frontier A.matchedLocus

theorem row_cut {U : Set T} (hu : IsClopen U) (d : A.N.rows Y.E) (f : X.tests.Test)
    [Decidable (C.value d ∈ U)] :
    A.rows.row d ((C.source.pull hu).cut f) = if C.value d ∈ U then A.rows.row d f else 0 := by
  classical
  split
  · next hd =>
    apply A.row_congr d
    intro p hp
    exact ((C.source.pull hu).normalized X.d p f).trans
      (ite_eq_left (show C.source.value p.val ∈ U by rw [C.matching d p hp]; exact hd))
  · next hd =>
    apply A.row_zero d
    intro p hp
    exact ((C.source.pull hu).normalized X.d p f).trans
      (ite_eq_right (show C.source.value p.val ∉ U by rw [C.matching d p hp]; exact hd))

variable [CharZero F]

theorem value_projected {d : A.N.rows Y.E} {x : rationalPoints Y.H}
    (hx : x ∈ Y.projectedClass d.val) : C.target.value x = C.value d := by
  obtain ⟨y, hy, rfl⟩ := hx
  change geometricConjugate Y.φ d.val.val y at hy
  have hs := A.N.strong_geometric (Y.E.geometric_project hy) d.property
  simpa only [TwistedSpace.conj_one] using
    C.target.stable d.val ⟨y, Y.E.regular_of_strong A.N hs⟩ hy 1

variable [T2Space T] [ZeroDimensionalSpace T]

/-- Away from boundary parameters one can cut the source test to obtain
compact row representatives without changing any nearby row. -/
theorem compact_near (bound : A.BoundedNorm) (f : X.tests.Test) {a : T}
    (ha : a ∉ C.boundary) :
    ∃ U : Set T, a ∈ U ∧ IsClopen U ∧ ∃ b : X.tests.Test, A.CompactRows b ∧
      ∀ d : A.N.rows Y.E, C.value d ∈ U → A.rows.row d b = A.rows.row d f := by
  classical
  obtain ⟨L, hl, hcl, meet⟩ := bound.support f
  have hc := ((hl.inter_right (isClosed_frontier (s := A.matchedLocus))).image
    C.target.continuous).isClosed
  obtain ⟨U, hu, hU, sub⟩ := exists_isClopen_mem_of_isOpen hc.isOpen_compl
    (show a ∉ C.target.value '' (L ∩ frontier A.matchedLocus) from
      fun h => ha (Set.image_mono Set.inter_subset_right h))
  refine ⟨U, hU, hu, (C.source.pull hu).cut f, ?_, fun d hd => by rw [C.row_cut, ite_eq_left hd]⟩
  apply A.compactRows_of_projected _ (hl.inter_right (hu.isClosed.preimage C.target.continuous))
  · rintro y ⟨hy, hv⟩
    apply A.matched_strong
    by_contra hn
    exact sub hv ⟨y, ⟨hy, hcl hy, fun h => hn (interior_subset h)⟩, rfl⟩
  intro d hd
  rw [C.row_cut] at hd
  split at hd
  · next hv =>
    obtain ⟨y, hy, he⟩ := meet d hd
    exact ⟨y, ⟨hy, by rwa [Set.mem_preimage, C.value_projected he]⟩, he⟩
  exact (hd rfl).elim

/-- Finite descent data are required only over values reached by the frontier. -/
theorem germs_of_boundary (var : A.SliceVariation) (bound : A.BoundedNorm)
    (desc : ∀ a ∈ C.boundary, ∃ D : ForwardDescent.{u,v} (X := X) (Y := Y), D.Covers C a) :
    C.Germs := by
  intro f a
  by_cases ha : a ∈ C.boundary
  · obtain ⟨D, hd⟩ := desc a ha
    exact D.solve hd f
  obtain ⟨U, hu, ho, b, hb, he⟩ := C.compact_near bound f ha
  obtain ⟨g, _, hg⟩ := A.transfer_compact b var hb
  exact ⟨U, hu, ho.isOpen, g, fun d hd => (hg d).trans (he d hd)⟩

/-- The same construction supplies local solutions on an ambient or Levi occurrence. -/
def solutionsOfBoundary (var : A.SliceVariation) (bound : A.BoundedNorm)
    (desc : ∀ a ∈ C.boundary, ∃ D : ForwardDescent.{u,v} (X := X) (Y := Y), D.Covers C a) :
    A.LocalSolutions.{u,z} where
  T := T
  chart := C
  germs := C.germs_of_boundary var bound desc

theorem existsMatches_of_boundary (var : A.SliceVariation) (bound : A.BoundedNorm)
    (desc : ∀ a ∈ C.boundary, ∃ D : ForwardDescent.{u,v} (X := X) (Y := Y), D.Covers C a) :
    A.rows.ExistsMatches :=
  (C.solutionsOfBoundary var bound desc).existsMatches

end Parameters
end Langlands.Endoscopy.SimultaneousTransfer.LocalMatching
