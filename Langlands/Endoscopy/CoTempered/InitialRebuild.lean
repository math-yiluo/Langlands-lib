import Langlands.Endoscopy.CoTempered.InitialReduction

/-! # Recovering the tempered blocks after the initial derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open scoped Classical

universe u
variable {W : Type u}

/-- Classes to process in the derivative reduction. -/
def initialOnes (φ : Multiset (W × ℕ)) : Finset W :=
  (φ.map Prod.fst).toFinset.filter fun b => (b, 1) ∈ φ

/-- Number of pairs of unitary factors to restore in the tempered part. -/
def initialUnits (φ : Multiset (W × ℕ)) (b : W) : ℕ :=
  φ.count (b,1) / 2 - if b ∈ initialPositive φ then 1 else 0

/-- Classes disappearing completely at length one and needed again for
reconstruction of the tempered part. -/
def initialGaps (φ : Multiset (W × ℕ)) : Finset W := initialEven φ \ initialPositive φ

/-- The residual parameter in the standard module of the initial case can
be recovered from the reduced parameter `δ` by adjoining pairs at length one.
The second clause identifies precisely the new generators. -/
def InitialRebuildStatement : Prop :=
  ∀ {W : Type u} (φ δ : Multiset (W × ℕ)),
    (∀ b d, (b,1) ∈ φ → (b,d) ∈ φ → Odd d) →
    δ + (∑ b ∈ initialOnes φ, initialLoss φ b) = φ →
    initialRest φ (initialPositive φ) =
      δ + (∑ b ∈ initialOnes φ, Multiset.replicate (2 * initialUnits φ b) (b,1)) ∧
    ∀ b d, (b,d) ∈ δ ↔ (b,d) ∈ initialRest φ (initialPositive φ) ∧
      ¬ (b ∈ initialGaps φ ∧ d = 1)

end Langlands.Endoscopy.CoTempered
