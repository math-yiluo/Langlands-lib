import Langlands.GroupScheme.Rational.WeylCharacterIntegralShift

/-! # The Weyl sum for a compact Cartan in a Hermitian grading -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open Langlands.LinearAlgebra.DominantTriangular (reflectionGroup)

namespace Langlands.Archimedean

universe u v

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Indices of roots positive for the base of a split pinning. -/
abbrev PositiveRootIndex (p : SplitPinning G) :=
  {i : p.rootIndex // p.rootDatum.root i ∈ p.positiveRootMonoid}

/-- A common Cartan realization for the full Lie algebra and the Levi of a
Hermitian grading, using split pinnings over the complex coefficient field.
The positive system comprises the compact positive roots and the roots of
the positive part of the grading. -/
structure HermitianCartanRootData (p : SplitPinning G) (q : SplitPinning H)
    (I : Type v) where
  lattice : characterLattice q.torus ≃ₗ[ℤ] characterLattice p.torus
  weyl : reflectionGroup q.rootDatum →* reflectionGroup p.rootDatum
  weyl_apply (w : reflectionGroup q.rootDatum) (μ : characterLattice q.torus) :
    (weyl w).val (lattice μ) = lattice (w.val μ)
  positiveRoots : PositiveRootIndex q ⊕ I ≃ PositiveRootIndex p
  compact_root (i : PositiveRootIndex q) :
    p.rootDatum.root (positiveRoots (.inl i)).val = lattice (q.rootDatum.root i.val)

namespace HermitianCartanRootData

variable {p : SplitPinning G} {q : SplitPinning H} {I : Type v}
  (D : HermitianCartanRootData p q I)

/-- The weight of a root line in the positive part of the grading. -/
def plusRoot (i : I) : characterLattice p.torus :=
  p.rootDatum.root (D.positiveRoots (.inr i)).val

/-- Evaluation of a weight at a point of the realized Cartan. -/
def characterValue (p : SplitPinning G) (t : rationalPoints p.torus.toGrp)
    (μ : characterLattice p.torus) : k :=
  (rationalCharacterEval ((rationalCharacters.equivCharacterLattice p.torus).symm μ) t : k)

end HermitianCartanRootData

open HermitianCartanRootData (characterValue)

/-- The compact Cartan Weyl sum in a compatible split realization of the
full and compact root systems. The compact representation has the same
highest weight as the full representation, as for the positive invariants
of a finite dimensional irreducible representation. The representatives
of the left cosets of the compact Weyl group act by pullback. The sum has
one term for each coset. -/
def HermitianWeylSumStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k]
    (G H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (p : SplitPinning G) (q : SplitPinning H) (I : Type v) [Fintype I]
    (D : HermitianCartanRootData p q I)
    (J : Type v) [Fintype J] (c : J → reflectionGroup p.rootDatum),
    Function.Bijective (fun x : J × reflectionGroup q.rootDatum => c x.1 * D.weyl x.2) →
    ∀ (δ : characterLattice q.torus),
    (∀ a : q.base.support, q.rootDatum.toLinearMap δ (q.rootDatum.coroot a) = 1) →
    (∀ a : p.base.support, p.rootDatum.toLinearMap (D.lattice δ) (p.rootDatum.coroot a) = 1) →
    ∀ (d dK : ℕ) (r : MatrixRepresentation G (Fin d)) (rK : MatrixRepresentation H (Fin dK))
      (lam : characterLattice q.torus),
    p.IsHighestWeight r (D.lattice lam) → q.IsHighestWeight rK lam →
    ∀ (t : rationalPoints p.torus.toGrp) (tK : J → rationalPoints q.torus.toGrp),
    (∀ i : PositiveRootIndex p, characterValue p t (-p.rootDatum.root i.val) ≠ 1) →
    (∀ j μ, characterValue q (tK j) μ = characterValue p t ((c j).val (D.lattice μ))) →
    (∑ j, Matrix.trace (rK.rationalMatrix (tK j ≫ q.inclusion.hom.hom) :
        Matrix (Fin dK) (Fin dK) k) /
        ∏ i, (1 - characterValue p t ((c j).val (-D.plusRoot i)))) =
      Matrix.trace (r.rationalMatrix (t ≫ p.inclusion.hom.hom) : Matrix (Fin d) (Fin d) k)

end Langlands.Archimedean
