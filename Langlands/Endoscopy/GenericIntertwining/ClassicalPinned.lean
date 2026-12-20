import Langlands.Endoscopy.GenericIntertwining.ClassicalOrbitFibre
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath
import Langlands.Endoscopy.GenericIntertwining.SignedOrbitClass

/-! # The pinned Weil action grouped by weights and by reduced roots -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar ClassicalWeight ClassicalFold VirtualRepresentation
open scoped Classical Pointwise

universe u v

namespace ClassicalPinned

variable {k : Kind} {n : ℕ}

/-- The three possible collections of absolute root lines. -/
inductive Shape where
  | split
  | pair
  | unitary
  deriving DecidableEq

/-- Use the positive representative for either sign of a reduced root. -/
def shape (L : Levi k n) (z : Lattice n) : Shape :=
  if (if z ∈ labels L then z else -z) ∈ positive k n then
    if OddUnitary L then .unitary else .split
  else .pair

variable {G : Type u} [Group G] [TopologicalSpace G]

abbrev Classes (G : Type u) [Group G] [TopologicalSpace G] :=
  ExactGrothendieckGroup (fun V : FiniteRepresentation.{0,u,v} ℂ G => V.IsContinuous)

/-- Classes of the pinned action on one reduced root, including its double. -/
def Shape.pinned (η : G →ₜ* ℂˣ) : Shape → Classes.{u,v} G
  | .split => ExactGrothendieckGroup.characterClass 1
  | .pair => ExactGrothendieckGroup.characterClass 1 + ExactGrothendieckGroup.characterClass η
  | .unitary => ExactGrothendieckGroup.characterClass 1 + ExactGrothendieckGroup.characterClass η +
      ExactGrothendieckGroup.characterClass η

/-- Positive absolute coroots restricting to the specified dual weight. -/
def lines (L : Levi k n) (β : Weight n) :=
  (positive k n).filter (fun α => restrict L α = β)

/-- The action on one weight space in a root basis. The moving coefficients
can depend on the choice of root vectors. -/
def RootBasis (L : Levi k n) (η : G →ₜ* ℂˣ) (β : Weight n)
    (V : FiniteRepresentation.{0,u,v} ℂ G) : Prop :=
  ∃ (σ : ↥(lines L β) → ↥(lines L β)) (B : Module.Basis ↥(lines L β) ℂ V)
      (c : ↥(lines L β) → ℂ),
    (∀ j, (σ j).val = L.galois.act j.val) ∧
    (∀ j, c j * c (σ j) = 1) ∧
    (∀ j, σ j = j → c j = if OddUnitary L then -1 else 1) ∧
    ∀ g j, V.representation g (B j) = if η g = 1 then B j else c j • B (σ j)

end ClassicalPinned

open ClassicalPinned

/-- The two decompositions have a common refinement in the exact
Grothendieck group of continuous representations. -/
def ClassicalPinnedStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
  ∀ {k : Kind} {n : ℕ} (L M N : Levi k n), L.Standard → Form L →
  ∀ (a b : Signed n) (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (V : Weight n → FiniteRepresentation.{0,u,v} ℂ G) (hV : ∀ β, (V β).IsContinuous),
    (∀ β ∈ P.returning, RootBasis L η β (V β)) →
    ∃ piece : Weight n → Lattice n → Classes.{u,v} G,
      (∀ β ∈ P.returning, ExactGrothendieckGroup.ofRepresentation
        (fun W : FiniteRepresentation.{0,u,v} ℂ G => W.IsContinuous) ⟨V β, hV β⟩ =
        ∑ z ∈ R.returning, piece β z) ∧
      (∀ z ∈ R.returning, (shape L z).pinned η = ∑ β ∈ P.returning, piece β z) ∧
      ∀ z ∈ R.returning, shape L (-z) = shape L z

end Langlands.Endoscopy.GenericIntertwining
