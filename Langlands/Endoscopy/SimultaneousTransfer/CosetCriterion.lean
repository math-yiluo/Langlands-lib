import Langlands.Endoscopy.SimultaneousTransfer.DomainGeometry
import Langlands.Endoscopy.SimultaneousTransfer.WeylSolutions

/-! # Detection and lifting on proper Levis using coset comparisons -/
noncomputable section
universe u v w z t r
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace LocalFamily.Transitions
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Z H : LocalFamily.{u,w} F} {D : Z.Transitions.{u,v,w}} {s : Z.X.D.Coherent}
  {p : Z.Proper} {G : D.family.Grading} {R : RowLaws.{u}}

local notation "d" => R.toDescentLaws

/-- Vanishing on dense sets in pair coordinates implies vanishing in every
elliptic coordinate of the representative, by pulling zero solutions back. -/
theorem LeviCosets.detect_generic (C : D.LeviCosets R s G p H) (hc : C.SolutionComparison R)
    (inv : (H.diagram d).EllipticInversion (H.rows d))
    (var : ∀ i : Z.pairFiber p, (Z.lower p i.val i.property).SliceVariation)
    {a : (Z.M p).tests.Q} (ha : a ∈ G.cusp p)
    (hz : ∀ i (hi : Z.label i = some p), (Z.lower p i hi).GenericSolution a 0) : a = 0 := by
  obtain ⟨hm, hw⟩ := (C.invariant a).mp ha
  apply C.source.injective
  rw [map_zero]
  apply inv.eq_of_onClass hm (Submodule.zero_mem _)
  intro e j
  have he : (H.main e).rows.Solves (C.source a) 0 := by
    apply (hc e _ _).mpr
    rw [LinearEquiv.symm_apply_apply, hw, map_zero]
    exact (hz _ _).solves R.locallyConstant (var (C.orbit e))
  exact (he j).symm.trans ((map_zero _).trans (map_zero _).symm)

variable (D s G R)

/-- Local comparisons on one representative. Only the row equations are transported. -/
structure CosetComparison (p : Z.Proper) where
  M : LocalFamily.{u,w} F
  C : D.LeviCosets R s G p M
  solutions : C.SolutionComparison R
  inv : (M.diagram d).EllipticInversion (M.rows d)
  Ω : Type z
  [top : TopologicalSpace Ω]
  π : (M.diagram d).Regular (M.rows d) → Option Ω
  compare : (M.diagram d).LocalComparison (M.rows d) π

variable (ok : D.family.Compatible) (B : ∀ p ∈ G.reps, D.CosetComparison.{u,v,w,z} s G R p)

include B in
theorem genericDetection_of_cosets
    (lower : ∀ p ∈ G.reps, ∀ i : Z.pairFiber p, (Z.lower p i.val i.property).SliceVariation) :
    G.GenericDetection := by
  intro p hp a ha hz
  let b := B p hp
  exact b.C.detect_generic b.solutions b.inv (lower p hp) ha hz

include ok B in
theorem genericLifting_of_cosets : G.GenericLifting R := by
  intro p hp y hy
  let b := B p hp
  let _ := b.top
  obtain ⟨a, h⟩ := (b.C.rows ok).lift_fixed (b.C.stableDomain b.solutions ok) b.inv b.compare
    (y := y) hy
  exact ⟨a, fun i => (Z.lower p i.val i.property).generic_of_solves (h i)⟩

include ok B in
/-- No existence assumption on the matching problems at proper Levis is needed. -/
theorem nonarchimedean_iff_of_cosets
    (lower : ∀ p ∈ G.reps, ∀ i : Z.pairFiber p, (Z.lower p i.val i.property).SliceVariation)
    (src : G.SourceGeometry) (tgt : G.TargetGeometry d)
    {U : Type t} [TopologicalSpace U] [ZeroDimensionalSpace U]
    {P : OrbitParameter Z.X.α U} (g : G.SourceGerms P)
    (inv : (D.family.diagram d).EllipticInversion (D.family.rows d))
    {Ω : Type r} [TopologicalSpace Ω] {π : (D.family.diagram d).Regular (D.family.rows d) → Option Ω}
    (h : (D.family.diagram d).LocalComparison (D.family.rows d) π)
    (var : ∀ e, (Z.main e).SliceVariation) :
    NonarchimedeanStatement (D.family.diagram d) (D.family.rows d) ↔
      ∀ e, LocalIndicators (Z.main e).singularSources (· ∈ (Z.main e).solvableTests) :=
  G.nonarchimedean_iff_indicators R ok (G.sourceSeparation_of_geometry R src)
    (D.genericDetection_of_cosets s G R B lower) inv src.finite g (G.targetLeading_of_geometry R tgt)
    (D.genericLifting_of_cosets s G R ok B) h var

end LocalFamily.Transitions
end Langlands.Endoscopy.SimultaneousTransfer
