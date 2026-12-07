import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Hilbert and Fréchet representations

The continuous action and the two carrier types follow Borel–Wallach (2000),
0.2.1–0.2.3. Admissibility expresses the finite multiplicity condition of 0.2.4
using the same finite-dimensional matrix models as the normed predicates in
`Langlands.Representation.Archimedean.SmoothVectors`.
-/

noncomputable section

open scoped InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

section TopologicalModule

variable {G : Type u} [Group G] [TopologicalSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (π : G →* (V →L[ℂ] V))

/-- Continuity of the action map `G × V → V` in the group and vector variables jointly. -/
def IsJointlyContinuous : Prop :=
  Continuous fun p : G × V => π p.1 p.2

/-- The carrier is nonzero and its only closed invariant subspaces are `⊥` and `⊤`. -/
def IsTopologicallyIrreducibleLC : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, IsClosed (W : Set V) →
    (∀ (g : G), ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The space of intertwiners out of a finite-dimensional matrix model, with the
same carrier as `Langlands.Archimedean.intertwiners` on normed spaces. -/
private def intertwinersLC (K : Subgroup G) (d : ℕ)
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] V) where
  carrier := {T | ∀ (k : K) (x : Fin d → ℂ), T (τ k *ᵥ x) = π (k : G) (T x)}
  zero_mem' := by
    intro k x
    simp
  add_mem' {S T} hS hT := by
    intro k x
    simp [hS k x, hT k x]
  smul_mem' c T hT := by
    intro k x
    simp [hT k x]

/-- Every continuous finite-dimensional representation of `K` has a
finite-dimensional space of intertwiners into `π`. -/
def IsAdmissibleLC (K : Subgroup G) : Prop :=
  ∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
    FiniteDimensional ℂ (intertwinersLC π K d τ)

end TopologicalModule

/-- A jointly continuous representation on a complex Hilbert space. -/
structure HilbertRepresentation (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The Hilbert space. -/
  Space : Type v
  [normedAddCommGroup : NormedAddCommGroup Space]
  [innerProductSpace : InnerProductSpace ℂ Space]
  [completeSpace : CompleteSpace Space]
  /-- The action by bounded complex-linear maps. -/
  action : G →* (Space →L[ℂ] Space)
  continuous_action : Langlands.Archimedean.IsContinuousRepresentation action

attribute [instance] HilbertRepresentation.normedAddCommGroup HilbertRepresentation.innerProductSpace
  HilbertRepresentation.completeSpace

/-- A jointly continuous representation on a Hausdorff complete locally convex
complex space with first countable topology. -/
structure FrechetRepresentation (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The Fréchet space. -/
  Space : Type v
  [addCommGroup : AddCommGroup Space]
  [complexModule : Module ℂ Space]
  /-- The uniformity supplies the topology and the notion of completeness. -/
  [uniformSpace : UniformSpace Space]
  [isUniformAddGroup : IsUniformAddGroup Space]
  [completeSpace : CompleteSpace Space]
  [t2Space : T2Space Space]
  [continuousSMul : ContinuousSMul ℂ Space]
  /-- Convexity refers to the real action obtained from the complex action. -/
  [locallyConvexSpace :
    letI := Module.restrictScalars ℝ ℂ Space
    LocallyConvexSpace ℝ Space]
  [firstCountableTopology : FirstCountableTopology Space]
  /-- The action by continuous complex-linear maps. -/
  action : G →* (Space →L[ℂ] Space)
  continuous_action : IsJointlyContinuous action

attribute [instance] FrechetRepresentation.addCommGroup FrechetRepresentation.complexModule
  FrechetRepresentation.uniformSpace FrechetRepresentation.isUniformAddGroup
  FrechetRepresentation.completeSpace FrechetRepresentation.t2Space FrechetRepresentation.continuousSMul
  FrechetRepresentation.firstCountableTopology

/-- Restriction of scalars along `ℝ → ℂ` on the Fréchet carrier. -/
instance FrechetRepresentation.realModule {G : Type u} [Group G] [TopologicalSpace G]
    (π : FrechetRepresentation.{u, v} G) : Module ℝ π.Space :=
  Module.restrictScalars ℝ ℂ π.Space

attribute [instance] FrechetRepresentation.locallyConvexSpace

namespace HilbertRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]
  (π : HilbertRepresentation.{u, v} G)

/-- A continuous complex-linear isomorphism intertwines the two actions. -/
def IsEquivalent (π' : HilbertRepresentation.{u, w} G) : Prop :=
  ∃ e : π.Space ≃L[ℂ] π'.Space, ∀ (g : G) (x : π.Space),
    e (π.action g x) = π'.action g (e x)

/-- Topological irreducibility of the Hilbert action. -/
def IsIrreducible : Prop :=
  Langlands.Archimedean.IsTopologicallyIrreducible π.action

/-- Every operator of the group action preserves the given inner product. -/
def IsUnitary : Prop :=
  ∀ (g : G) (x y : π.Space), ⟪π.action g x, π.action g y⟫_ℂ = ⟪x, y⟫_ℂ

end HilbertRepresentation

end Langlands.RealReductive
