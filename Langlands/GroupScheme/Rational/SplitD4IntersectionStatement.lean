import Langlands.GroupScheme.OrthogonalMatrix.Roots
import Langlands.GroupScheme.Rational.ClosedRootSubsetStatements

/-! # The split D₄ obstruction to intersection for closed root subsets -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace SplitD4

open OrthogonalMatrix

variable (k : Type) [Field k]

/-- Split SO₈ as the identity component of the isometry group of four hyperbolic planes. -/
abbrev so := identityComponent (groupScheme (Fin 4) (CommRingCat.of k))

/-- Its diagonal torus. -/
abbrev torus := splitTorus.commGroupScheme (Spec (CommRingCat.of k)) (ULift (Fin 4))

/-- The cocharacter with exponents `w` on the first four coordinate lines. -/
def cochar (w : Fin 4 → ℤ) : cocharacterLattice (torus k) :=
  (GeneralLinear.cocharacterCoordEquiv (Fin 4) k).symm w

/-- Roots with even pairing against `w`. For binary `w` these have both indices
in the same fibre of `w`. -/
def blockRoots (w : Fin 4 → ℤ) : Set (characterLattice (torus k)) :=
  {α | α ∈ relativeRoots (identityTorus (Fin 4) k) ∧
    2 ∣ latticePairing (torus k) α (cochar k w)}

/-- The partition `12 | 34`, with indices numbered from one. -/
def rows : Fin 4 → ℤ := ![0, 0, 1, 1]

/-- The partition `13 | 24`, with indices numbered from one. -/
def cols : Fin 4 → ℤ := ![0, 1, 0, 1]

/-- The standard matrix of a point of SO₈ over a test scheme. -/
def matrix {U : Over (Spec (CommRingCat.of k))} (g : U ⟶ (so k).X) :
    Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) Γ(U.left, ⊤) :=
  pointsEquiv (Fin 4) _ U (g ≫ (identityComponentι (groupScheme (Fin 4) (CommRingCat.of k))).hom.hom)

/-- The two closed subsystems have convex empty intersection. The diagonal torus
represents the group for the intersection, and the exchange matrix belongs to
both generated groups on the reduced base test but lies outside the torus. -/
def CounterexampleStatement : Prop :=
  ∀ (k : Type) [Field k],
    let i := identityTorus (Fin 4) k
    let S := blockRoots k rows
    let X := blockRoots k cols
    let U := Over.mk (𝟙 (Spec (CommRingCat.of k)))
    IsConnectedReductive (so k) ∧ IsMaximalSplitTorus i ∧
    IsClosedRootSubset (relativeRoots i) S ∧ IsClosedRootSubset (relativeRoots i) X ∧
    S ∩ X = ∅ ∧ IsConvexRootSubset (relativeRoots i) (S ∩ X) ∧
    IsRootSubsetGroup i (S ∩ X) i ∧ IsReduced U.left ∧
    ∃ (H K : GroupScheme (Spec (CommRingCat.of k))) (h : H ⟶ so k) (q : K ⟶ so k),
      IsRootSubsetGroup i S h ∧ IsRootSubsetGroup i X q ∧
      ∃ g : U ⟶ (so k).X, matrix k g = polarMatrix (Fin 4) Γ(U.left, ⊤) ∧
        g ∈ (SubgroupFunctor.range h).carrier U ∧ g ∈ (SubgroupFunctor.range q).carrier U ∧
        g ∉ (SubgroupFunctor.range i).carrier U

end SplitD4

/-- Negation of the closed-subset assertion with only the intersection convex. -/
def ClosedRootSubsetGroupIntersectionRefutationStatement : Prop :=
  ¬ ClosedRootSubsetGroupIntersectionStatement.{0}

end Langlands.GroupScheme
