import Langlands.GroupScheme.MatrixRepresentation.SchemeAction
import Langlands.GroupScheme.Rational.ValuedRepresentationBaseChange
import Langlands.GroupScheme.SchemeActionOrbit
import Langlands.GroupScheme.Dynamic.CocharacterWeightCriterion
import Langlands.GroupScheme.Reductive.Basic

/-! # Rational Hilbert–Mumford over a finite field -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace Langlands.GroupScheme.MatrixRepresentation

/-- A vector is contracted by a cocharacter over the ground field when
its Laurent orbit coordinates have only strictly positive exponents. -/
def HasRationalLaurentContraction {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} {n : ℕ}
    (ρ : MatrixRepresentation H (Fin n)) (v : Fin n → k) : Prop :=
  ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H,
    let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k
    ∀ (i : Fin n) (j : ℤ), j ≤ 0 →
      (ρ.affineAction (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial k))
        (t ≫ χ.hom.hom) (fun i => LaurentPolynomial.C (v i)) i : LaurentPolynomial k).coeff j = 0

/-- The finite-field case of rational Hilbert–Mumford for instability at
zero in a finite-dimensional representation. -/
def FiniteFieldRationalHilbertMumfordStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom],
    IsConnectedReductive H →
    ∀ (n : ℕ) (ρ : MatrixRepresentation H (Fin n)) (v : Fin n → k),
      let B := AlgebraicClosure k
      let v' := constantCoefficientPoint (R := CommRingCat.of B) (fun i => algebraMap k B (v i))
      let z := constantCoefficientPoint (R := CommRingCat.of B) (0 : Fin n → B)
      z.left (IsLocalRing.closedPoint B) ∈
        closure ((ρ.baseChange (Spec.algebraMap k B)).schemeAction.orbit v') →
      ρ.HasRationalLaurentContraction v

end Langlands.GroupScheme.MatrixRepresentation
