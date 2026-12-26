import Langlands.GroupScheme.Rational.FiniteIndexPolynomialVanishing

/-! # Matrix polynomials vanishing on rational points vanish on all points

Let `ρ` be a matrix representation of a connected reductive group `G` over an infinite field
`k`. A polynomial in the matrix entries of `ρ` and of its inverse that vanishes at the matrix of
every rational point vanishes at the matrix of every point of `G` with coefficients in any
`k`-algebra. The rational points are Zariski dense (`reductiveRationalPointDensity`) and `G` is
reduced, so the global function of the polynomial vanishes; its pullback to a point over a test
algebra is the value of the polynomial at the matrix of that point
(`appTop_matrixFunction_test`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial Opposite
open Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.MatrixRepresentation

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n] (ρ : MatrixRepresentation G n)

local instance sectionsAlgebraTest (T : Over (Spec (CommRingCat.of k))) :
    Algebra k Γ(T.left, ⊤) :=
  ((algΓ (CommRingCat.of k)).obj T).unop.algebra

/-- Pulling the function of `p` back to a point over a test algebra `S` gives the value of `p`
at the matrix of that point. -/
theorem appTop_matrixFunction_test (S : Type u) [CommRing S] [Algebra k S]
    (x : G.affinePoints (CommAlgCat.of k S)) (p : MvPolynomial (Coordinate n) k) :
    x.left.appTop (ρ.matrixFunction p) =
      Dynamic.affineTestEquiv k S
        (aeval (R := k) (values (ρ.affineMatrix (CommAlgCat.of k S) x)) p) := by
  have h1 := aeval_values_pointsEquiv (k := k) (n := n) G.X ρ.hom.hom p
  have h2 := aeval_values_pointsEquiv (k := k) (n := n) _ (x ≫ ρ.hom.hom) p
  have hcompare : pointsEquiv n _ _ (x ≫ ρ.hom.hom) =
      Matrix.GeneralLinearGroup.map (Dynamic.affineTestEquiv k S).toRingHom
        (ρ.affineMatrix (CommAlgCat.of k S) x) :=
    ρ.pointMatrix_eq_affineMatrix _ x
  have h3 : ∀ t, x.left.appTop (ρ.hom.hom.left.appTop t) =
      (x ≫ ρ.hom.hom).left.appTop t := fun t => by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  rw [matrixFunction, h1]
  refine (h3 _).trans (h2.symm.trans ?_)
  rw [hcompare, values_map]
  exact (MvPolynomial.comp_aeval_apply (f := values (ρ.affineMatrix (CommAlgCat.of k S) x))
    (Dynamic.affineTestEquiv k S).toAlgHom p).symm

/-- Over an infinite field, a matrix polynomial that vanishes on the matrices of the rational
points of a connected reductive group vanishes on the matrices of its points with coefficients
in every `k`-algebra. -/
theorem eval_eq_zero_of_rational [Infinite k] (hG : IsConnectedReductive G)
    (p : MvPolynomial (Coordinate n) k)
    (hp : ∀ g : G.affinePoints (CommAlgCat.of k k),
      eval (values (ρ.affineMatrix (CommAlgCat.of k k) g)) p = 0)
    (S : Type u) [CommRing S] [Algebra k S] (g : G.affinePoints (CommAlgCat.of k S)) :
    aeval (R := k) (values (ρ.affineMatrix (CommAlgCat.of k S) g)) p = 0 := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsIntegral G.X.left := CharacterLatticeProof.isIntegral_of_smooth k G.X.hom
  have hzero : ρ.matrixFunction p = 0 := by
    apply RationalDensity.rationalPointsDetectFunctions_of_dense (X := G.X)
      (reductiveRationalPointDensity k G hG)
    intro x
    have h := ρ.appTop_matrixFunction (GaloisPointComparison.rationalCoeffEquiv k G x) p
    rw [GaloisPointComparison.rationalCoeffEquiv_left] at h
    refine h.trans ?_
    rw [hp, map_zero]
    rfl
  have h := ρ.appTop_matrixFunction_test S g p
  rw [hzero, map_zero] at h
  exact (Dynamic.affineTestEquiv k S).injective (h.symm.trans (map_zero _).symm)

end Langlands.GroupScheme.MatrixRepresentation
