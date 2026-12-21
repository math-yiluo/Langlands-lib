import Langlands.Endoscopy.Classical.TitsRootAction
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath
import Langlands.Endoscopy.GenericIntertwining.ClassicalFold

/-! # Inversion products for a stabilizer of the Levi parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining ClassicalTits LiftScalar ClassicalWeight ClassicalFold
open scoped Classical Pointwise

universe d

namespace WeylInversions

variable {n : ℕ} {k : Kind}

def move (a : Signed n) (β : Weight n) : Weight n := fun y => β (a.inverse.act y)

/-- Positive labels that become negative. -/
def reverses {V : Type*} [AddCommGroup V] [DecidableEq V] (S : Finset V) (u : V → V) :=
  (S ∪ -S).filter fun β => β ∈ S ∧ -u β ∈ S

variable (L : Levi k n) (ε : Weight n → ℂˣ) (lam : Lattice n → ℂˣ) (a : Signed n)

def epsilon := ∏ β ∈ reverses (positiveWeights L) (move a), ε β

def lambda := ∏ z ∈ reverses (labels L) a.act, lam z

def multiplier := (lambda L lam a)⁻¹ * epsilon L ε a

/-- Invariance on individual signed labels under the first Weyl element. -/
def Stable : Prop :=
  (∀ β ∈ positiveWeights L ∪ -positiveWeights L, ε (move a β) = ε β) ∧
  (∀ z ∈ labels L ∪ -labels L, lam (a.act z) = lam z)

end WeylInversions

open WeylInversions

/-- For a single Levi and fixed factor functions, the second factor product
can be computed in the middle coordinates. The direct one uses the composite. -/
def WeylInversionsStatement : Prop :=
  ∀ {k : Kind} {n : ℕ} (L : Levi k n) (a b : Signed n)
    {D : Type d} [AddCommGroup D] (B : Factors (Weight n) (Lattice n) D)
    (x : L.splitCenter) (c : Weight n → L.splitCenter) (A : Path (Lattice n)),
    ClassicalWeight.Realizes L L L a b B.dual x c →
    ClassicalFold.Realizes L L L a b A B.reduced →
    let ε := B.epsilon
    let lam := fun z => (B.rank z).factor
    Stable L ε lam a →
    multiplier L ε lam (Signed.identity n) = 1 ∧
    B.first = multiplier L ε lam a ∧ B.second = multiplier L ε lam b ∧
    B.direct = multiplier L ε lam (b.comp a)

end Langlands.Endoscopy.CoTempered
