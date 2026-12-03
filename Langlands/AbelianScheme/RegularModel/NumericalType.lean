import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Numerical types of regular curve models -/

open scoped BigOperators

namespace Langlands.AbelianScheme

/-- The simple graph of positive off-diagonal entries of a symmetric integer matrix. -/
def intersectionGraph {ι : Type*} (A : Matrix ι ι ℤ) (hs : A.IsSymm) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ 0 < A i j
  symm := ⟨fun {i j} hij ↦ ⟨hij.1.symm, (hs.apply i j).symm ▸ hij.2⟩⟩
  loopless := ⟨fun _ hij ↦ hij.1 rfl⟩

/-- The multiplicities, intersection numbers, constant-field degrees and component genera
of a numerical type (Stacks Project, Semistable Reduction, Definition 3.1). -/
structure NumericalType where
  n : ℕ
  multiplicity : Fin n → ℤ
  intersection : Matrix (Fin n) (Fin n) ℤ
  constantDegree : Fin n → ℤ
  componentGenus : Fin n → ℕ
  multiplicity_pos : ∀ i, 0 < multiplicity i
  constantDegree_pos : ∀ i, 0 < constantDegree i
  symmetric : intersection.IsSymm
  offDiagonal_nonneg : ∀ i j, i ≠ j → 0 ≤ intersection i j
  connected : (intersectionGraph intersection symmetric).Connected
  mulVec_multiplicity : intersection.mulVec multiplicity = 0
  constantDegree_dvd : ∀ i j, constantDegree i ∣ intersection i j

namespace NumericalType

variable (T : NumericalType)

/-- The genus formula of Definition 3.4, with the denominator cleared. -/
def HasGenus (g : ℤ) : Prop :=
  2 * (g - 1) = ∑ i, T.multiplicity i *
    (2 * T.constantDegree i * ((T.componentGenus i : ℤ) - 1) - T.intersection i i)

/-- A numerical type is minimal when it has no component of genus zero whose
self-intersection is the negative of its constant-field degree (Definition 3.12). -/
def IsMinimal : Prop :=
  ∀ i, T.componentGenus i = 0 → T.intersection i i ≠ -T.constantDegree i

/-- The edges of the intersection graph, oriented by the order of the indices. -/
def edges : Finset (Fin T.n × Fin T.n) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2 ∧ 0 < T.intersection ij.1 ij.2

/-- The cycle rank of the intersection graph (Definition 3.11). -/
def topologicalGenus : ℕ :=
  1 + T.edges.card - T.n

/-- The row-normalized intersection matrix of Definition 4.1. The row with index `i`
is divided by the constant-field degree of component `i`. -/
def degreeMatrix : Matrix (Fin T.n) (Fin T.n) ℤ :=
  fun i j ↦ T.intersection i j / T.constantDegree i

/-- The Picard group of the numerical type is the cokernel of the row-normalized
intersection matrix (Definition 4.1). -/
abbrev Pic :=
  (Fin T.n → ℤ) ⧸ LinearMap.range T.degreeMatrix.mulVecLin

end NumericalType

end Langlands.AbelianScheme
