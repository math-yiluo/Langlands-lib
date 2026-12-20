import Langlands.Endoscopy.Classical.TitsLevi
import Langlands.Endoscopy.GenericIntertwining.LiftScalar

/-! # Orbit sums for the path of reduced relative roots -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits LiftScalar
open scoped Classical Pointwise

namespace ClassicalFold

variable {k : Kind} {n : ℕ}

/-- Label an orbit by the sum of its distinct elements. For an orbit of
size two this can also be the label of a fixed absolute coroot. -/
def fold (L : Levi k n) (α : Lattice n) : Lattice n :=
  if L.galois.act α = α then α else α + L.galois.act α

def labels (L : Levi k n) := (positive k n).image (fold L)

/-- All three inversion sets and the returning set are images under the
source fold. Each returning label takes its entire positive fibre. -/
structure Realizes (L M N : Levi k n) (a b : Signed n) (A R : Path (Lattice n)) : Prop where
  abs₁ : A.P₁ = positive k n
  abs₂ : A.P₂ = positive k n
  abs₃ : A.P₃ = positive k n
  act₁ : A.w₁ = a.act
  act₂ : A.w₂ = b.act
  rel₁ : R.P₁ = labels L
  rel₂ : R.P₂ = labels M
  rel₃ : R.P₃ = labels N
  step₁ : R.w₁ = a.act
  step₂ : R.w₂ = b.act
  first : R.first = A.first.image (fold L)
  second : R.second = A.second.image (fold L)
  direct : R.direct = A.direct.image (fold L)
  image : R.returning = (returning k a b).image (fold L)
  full : ∀ z ∈ R.returning, (returning k a b).filter (fun α => fold L α = z) =
    (positive k n).filter (fun α => fold L α = z)

end ClassicalFold

/-- Transport of orbit-sum labels along a classical relative Weyl path. -/
def ClassicalFoldStatement : Prop :=
  ∀ (k : Kind) (n : ℕ) (L M N : Levi k n), L.Standard → M.Standard → N.Standard →
    ∀ (a b : Signed n), L.Relative M a → M.Relative N b →
      ∃ A R : Path (Lattice n), ClassicalFold.Realizes L M N a b A R

end Langlands.Endoscopy.GenericIntertwining
