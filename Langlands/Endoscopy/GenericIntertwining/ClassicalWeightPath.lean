import Langlands.Endoscopy.Classical.TitsLevi
import Langlands.Endoscopy.GenericIntertwining.CorootFibres
import Langlands.Endoscopy.GenericIntertwining.LiftScalar

/-! # Dual Levi weights on the classical signed lattices -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar
open scoped Classical Pointwise

namespace ClassicalWeight

variable {n : ℕ} {k : Kind}

/-- A common ambient group for weights restricted to different split centres.
A restricted functional is extended by zero off its own lattice. -/
abbrev Weight (n : ℕ) := Lattice n → ℤ

def restrict (L : Levi k n) : Lattice n →+ Weight n where
  toFun α y := if y ∈ L.splitCenter then dotProduct α y else 0
  map_zero' := by ext y; simp
  map_add' α β := by ext y; simp only [Pi.add_apply, add_dotProduct]; split <;> simp

/-- The positive weights of the dual nilradical, retaining multiples. -/
def positiveWeights (L : Levi k n) : Finset (Weight n) :=
  CorootFibres.positive (positive k n) (restrict L)

/-- On split central cocharacters and on all test functions this is the
transport induced by the signed action. -/
structure Transport (L M : Levi k n) (a : Signed n) (u : Weight n →+ Weight n) : Prop where
  center : ∀ y, a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter
  eval : ∀ f y, u f (a.act y) = f y
  comm : ∀ α, restrict M (a.act α) = u (restrict L α)

/-- The path of dual weights and the cocharacters in the source split centre. -/
structure Realizes (L M N : Levi k n) (a b : Signed n) (P : Path (Weight n))
    (x : L.splitCenter) (c : Weight n → L.splitCenter) : Prop where
  first : P.P₁ = positiveWeights L
  middle : P.P₂ = positiveWeights M
  last : P.P₃ = positiveWeights N
  step₁ : Transport L M a P.w₁
  step₂ : Transport M N b P.w₂
  defect_eq : x.val = defect k a b
  image : (returning k a b).image (restrict L) = P.returning
  full : ∀ β ∈ P.returning, (returning k a b).filter (fun α => restrict L α = β) =
    (positive k n).filter (fun α => restrict L α = β)
  weight : ∀ β ∈ P.returning, (c β).val =
    ∑ α ∈ (returning k a b).filter (fun α => restrict L α = β), α

end ClassicalWeight

open ClassicalWeight

/-- Realization of the dual weight path and the two coroot sum identities
for three standard classical Levi lattices. -/
def ClassicalWeightPathStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (L M N : Levi k n), L.Standard → M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
      ∃ (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter),
        Realizes L M N a b P x c

end Langlands.Endoscopy.GenericIntertwining
