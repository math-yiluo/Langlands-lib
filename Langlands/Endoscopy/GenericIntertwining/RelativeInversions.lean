import Langlands.Endoscopy.CoTempered.WeylInversions
import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned

/-! # Individual inversion products between different signed Levis -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned
open CoTempered.WeylInversions (move)
open scoped Classical Pointwise

universe d

namespace RelativeInversions

variable {k : Kind} {n : ℕ}

/-- Compare positivity in the source with negativity in the target. -/
def inverted {T : Type*} [AddCommGroup T] [DecidableEq T]
    (S S' : Finset T) (u : T → T) := S.filter fun x => -u x ∈ S'

/-- Multiplier attached to a single arrow with factors in its source coordinates. -/
def multiplier (L M : Levi k n) (ε : Weight n → ℂˣ) (lam : Lattice n → ℂˣ) (a : Signed n) :=
  (∏ z ∈ inverted (labels L) (labels M) a.act, lam z)⁻¹ *
    ∏ β ∈ inverted (positiveWeights L) (positiveWeights M) (move a), ε β

end RelativeInversions

open RelativeInversions

/-- Express the second factor on the middle Levi with the transported functions.
For classical diagrams the rank-one shape is intrinsic to the middle label. -/
def RelativeInversionsStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L M N : Levi k n) (a b : Signed n), L.Relative M a →
  ∀ {D : Type d} [AddCommGroup D] (B : Factors (Weight n) (Lattice n) D)
    (x : L.splitCenter) (c : Weight n → L.splitCenter) (A : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b B.dual x c →
    ClassicalFold.Realizes L M N a b A B.reduced →
    let ε := B.epsilon
    let lam := fun z => (B.rank z).factor
    B.first = multiplier L M ε lam a ∧
    B.second = multiplier M N (ε ∘ move a.inverse) (lam ∘ a.inverse.act) b ∧
    B.direct = multiplier L N ε lam (b.comp a) ∧
    (L.Standard → M.Standard → Form L → Form M →
      ∀ z ∈ labels M, shape L (a.inverse.act z) = shape M z)

end Langlands.Endoscopy.GenericIntertwining
