import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant

/-! # From classical block labels to the Artin weights of a coroot fibre -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned ArthurNormalization Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart

universe u v

namespace ArtinBlocks

/-- The differences from two sets of standard weights enumerate a coroot fibre. -/
def DifferenceLabels {n : ℕ} (A B s : Finset (Lattice n)) : Prop :=
  (∀ a ∈ A, ∀ b ∈ B, a - b ∈ s) ∧
    ∀ z ∈ s, ∃! t : ↥A × ↥B, t.1.val - t.2.val = z

/-- Unordered pairs from a single weight set enumerate a coroot fibre,
allowing repetition exactly in the symmetric square. -/
def SquareLabels {n : ℕ} (δ : ℂ) (A s : Finset (Lattice n)) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a ≠ b ∨ δ = 1 → a + b ∈ s) ∧
  (∀ z ∈ s, ∃ a ∈ A, ∃ b ∈ A, (a ≠ b ∨ δ = 1) ∧ a + b = z) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

end ArtinBlocks

open ArtinBlocks

/-- Compute the Weil weights of a block pair above minus one from the
standard diagonals at the inverse lift and an enumeration of its coroot fibre. -/
def PadicBlockWeightsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (w : ClassicalReflection.Tower.base F), reciprocityUnits F e (baseExtension F) w = -1 →
  ∀ {k : Kind} {n : ℕ} (L : Levi k n)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F)), BlockPairs L X pair →
  ∀ χ ∈ standardWeights L, ∀ χ' ∈ standardWeights L,
    χ - χ' ≠ 0 → χ - χ' ∈ restrictedCoroots L →
  ∀ (τ : Lattice n →+ Additive ℂˣ) (A B : Finset (Lattice n)),
    IndexedDiagonal ((X χ).2.val (w⁻¹,1)) (fun i : ↥A => ((τ i.val).toMul : ℂ)) →
    (χ' ≠ -χ → IndexedDiagonal ((X χ').2.val (w⁻¹,1)) (fun i : ↥B => ((τ i.val).toMul : ℂ)) ∧
      DifferenceLabels A B (lines L (χ - χ'))) →
    (χ' = -χ → SquareLabels (squareSign k) A (lines L (χ - χ'))) →
    LiftScalar.HasWeights ((pair (χ - χ')).representation w) τ (lines L (χ - χ'))

end Langlands.Endoscopy.GenericIntertwining
