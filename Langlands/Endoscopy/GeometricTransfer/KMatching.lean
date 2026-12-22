import Langlands.Endoscopy.GeometricTransfer.KOrbital
import Langlands.Endoscopy.GeometricTransfer.ArchRawMatching
import Langlands.Endoscopy.GeometricTransfer.ArchProductMatching

/-! # Transfer from the components of a real K-space to one auxiliary space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.Analysis Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

variable {G H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}

/-- A norm chart with its determinant, rational representatives and factor values. -/
structure RowData (α : G ≅ G) [IsAffineHom G.X.hom] (E : Auxiliary θ φ) where
  N : NormData α θ
  R : ∀ δ : N.rows E, N.Representatives E δ.val
  b : N.Pairs E → ℂˣ

namespace Component
variable (c : Component α)

abbrev Rows (E : Auxiliary θ φ) :=
  letI := c.affineHom
  RowData α E

def regular (r : c.Rows E) : Set (Regular φ) :=
  letI := c.affineHom
  r.N.rows E

end Component

variable [IsAffine H.X.left] [IsAffine J.X.left] [IsAffineHom J.X.hom]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  (S : StableData E) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  (k : ArchIntegrals.StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)

namespace Component
variable (c : Component α) (r : c.Rows E)

/-- The input existence problem in the original single-datum conventions. -/
def RawExists : Prop :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  ∀ f : ManifoldTestFunction 𝓘(ℝ, c.V) (rationalPoints G),
    ∃ g : auxiliaryTests S W, Matches r.N c.D S r.b f g

def SameRoots : Prop :=
  letI := c.affineHom
  ArchIntegrals.SameRoots (E := E) r.N T

def matching : Matching c.orbital.tests (ArchIntegrals.stableSpace S W k T).tests := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  exact ArchIntegrals.matching r.N c.D c.M S c.V W c.h k r.R T r.b

theorem exists_matches (hd : SameRoots T c r) (he : RawExists S W c r) :
    (matching S W k T c r).ExistsMatches := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  let := c.lie
  exact ArchIntegrals.exists_of_raw r.N c.D c.M S c.V W c.h k r.R T r.b hd he

/-- Explicit component contribution in full-centralizer coordinates. -/
def contribution (δ : c.regular r) (f : c.orbital.tests.Test) : ℂ := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  exact ArchIntegrals.twistDet r.N * ((targetRoot δ.val : ℂ) *
    transferSum (V := c.V) r.N c.D r.b δ.val (r.R δ) f)

theorem row (δ : c.regular r) (f : c.orbital.tests.Test) :
    (matching S W k T c r).row δ f = contribution c r δ f := by
  let := c.affine
  let := c.affineHom
  let := c.finiteType
  let := c.norm
  let := c.normedSpace
  let := c.charts
  let := c.lie
  exact ArchIntegrals.row_transferSum r.N c.D c.M S c.V W c.h k r.R T r.b δ f

end Component

/-- Use the finiteness built into a multiple group. -/
@[instance_reducible] def indexFintype (K : MW.KSpace) : Fintype K.family.Index :=
  letI := K.family.finite
  Fintype.ofFinite _

attribute [local instance] indexFintype

variable {K : MW.KSpace} (C : Data K) (R : ∀ i, (C i).Rows E)

def regular : Set (Regular φ) := {δ | ∀ i, δ ∈ (C i).regular (R i)}

def matching (C : Data K) (S : StableData E) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
    (k : ArchIntegrals.StableConverges S W) (T : ∀ p : Regular φ, StableRepresentatives φ p)
    (R : ∀ i, (C i).Rows E) : Matching (invariant C).tests (ArchIntegrals.stableSpace S W k T).tests :=
  ArchOrbital.Family.matching (fun i => (C i).orbital) measureFrame
    (fun i => Component.matching S W k T (C i) (R i))

theorem row (δ : regular C R) (f : ∀ i, (C i).orbital.tests.Test) :
    (matching C S W k T R).row δ f =
      ∑ i, Component.contribution (C i) (R i) ⟨δ.val, δ.property i⟩ (f i) := by
  refine (ArchOrbital.Family.row (fun i => (C i).orbital) measureFrame
    (fun i => Component.matching S W k T (C i) (R i)) δ f).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    Component.row S W k T (C i) (R i) ⟨δ.val, δ.property i⟩ (f i)

theorem exists_matches (hd : ∀ i, Component.SameRoots T (C i) (R i))
    (he : ∀ i, Component.RawExists S W (C i) (R i)) : (matching C S W k T R).ExistsMatches :=
  ArchOrbital.Family.exists_matches (fun i => (C i).orbital) measureFrame
    (fun i => Component.matching S W k T (C i) (R i))
    (fun i => Component.exists_matches S W k T (C i) (R i) (hd i) (he i))

omit [IsAffineHom J.X.hom] in
/-- It suffices that the simultaneous ambient-regular locus is dense. -/
theorem determines (hc : ∀ g, Continuous (fun p => ArchIntegrals.stable S W k T p g))
    (hr : Dense (regular C R)) : (matching C S W k T R).Determines := by
  intro g hg
  have hz : regular C R ⊆ {p | ArchIntegrals.stable S W k T p g = 0} := fun p hp => hg ⟨p, hp⟩
  exact (Submodule.mem_iInf _).mpr fun p =>
    closure_minimal hz (isClosed_eq (hc g) continuous_const) (hr p)

theorem unique_transfer (hd : ∀ i, Component.SameRoots T (C i) (R i))
    (he : ∀ i, Component.RawExists S W (C i) (R i))
    (hc : ∀ g, Continuous (fun p => ArchIntegrals.stable S W k T p g)) (hr : Dense (regular C R)) :
    ∃! L : I C →ₗ[ℂ] ArchIntegrals.SI S W k T, (matching C S W k T R).IsTransfer L :=
  transferDescent _ _ _ (exists_matches S W k T C R hd he) (determines S W k T C R hc hr)

end Langlands.Endoscopy.GeometricTransfer.KOrbital
