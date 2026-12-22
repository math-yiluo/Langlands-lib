import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant

/-! # Recovering a pinned diagram action from a signed triangular diagonal -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalFold ClassicalPinned ClassicalWeight LiftScalar
open scoped Classical

universe u v

/-- A triangular action with one specified diagonal value for each label. -/
def ArtinBlocks.DiagonalOn {T : Type} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (s : Finset T) (d : ↥s → ℂ) : Prop :=
  ∃ (f : Fin s.card ≃ ↥s) (b : Module.Basis (Fin s.card) ℂ V),
    (LinearMap.toMatrix b b A).IsUpperTriangular ∧ ∀ i, LinearMap.toMatrix b b A i i = d (f i)

/-- Mark one member of each exchanged pair and exactly the odd unitary fixed lines. -/
def ArtinBlocks.DiagramSigns {k : Kind} {n : ℕ} (L : Levi k n) (β : Weight n)
    (mark : ↥(lines L β) → Bool) : Prop :=
  ∃ σ : ↥(lines L β) → ↥(lines L β), Function.Involutive σ ∧
    (∀ j, (σ j).val = L.galois.act j.val) ∧
    (∀ j, σ j ≠ j → mark (σ j) = !(mark j)) ∧
    ∀ j, σ j = j → mark j = decide (OddUnitary L)

open ArtinBlocks

/-- Remove the diagram eigencharacters at one Weil element, retaining the
prescribed torus weights and a continuous representation on the root lines. -/
def QuadraticRootBasisStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
  ∀ {k : Kind} {n : ℕ} (L : Levi k n) (β : Weight n) (mark : ↥(lines L β) → Bool),
    DiagramSigns L β mark →
  ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (w : G) (A : Module.End ℂ V) (τ : Lattice n →+ Additive ℂˣ),
    DiagonalOn A (lines L β)
      (fun j => ((τ j.val).toMul : ℂ) * (SignedOrbit.character η (mark j) w : ℂ)) →
    ∃ R : FiniteRepresentation.{0,u,v} ℂ G, R.IsContinuous ∧ RootBasis L η β R ∧
      LeviPart A (R.representation w) τ (lines L β)

end Langlands.Endoscopy.GenericIntertwining
