# Matrix polynomials vanishing on rational points vanish on all points

This helper module shows that, for a connected reductive group over an infinite field, a
polynomial identity in the matrix entries of a representation that holds at every rational
point holds at every point with coefficients in an arbitrary algebra.

## Setting

`k` is a field, `G : GroupScheme (Spec (CommRingCat.of k))`, and
`ρ : MatrixRepresentation G n` with `n` a finite type. For a commutative `k`-algebra `S`, the
points of `G` with coefficients in `S` are `G.affinePoints (CommAlgCat.of k S)`, and
`ρ.affineMatrix (CommAlgCat.of k S)` sends such a point to its matrix in `GL n S`.
Polynomials are in `MvPolynomial (Coordinate n) k` (matrix entries and inverse entries). They
are evaluated at a matrix over `S` by `aeval (R := k)` applied to `values`, and at a matrix over
`k` by `eval` applied to `values`.

## Declarations

- `MatrixRepresentation.appTop_matrixFunction_test`: for a point `x` with coefficients in `S`,
  pulling the global function `matrixFunction p` (from
  `Langlands.GroupScheme.Rational.FiniteIndexPolynomialVanishing`) back along `x` gives the value
  `p(ρ(x))`, transported by `Dynamic.affineTestEquiv k S`. This extends
  `MatrixRepresentation.appTop_matrixFunction`, which treats rational points, to all test
  algebras. The proof compares the matrix of `x ≫ ρ.hom.hom` from `pointsEquiv` with
  `ρ.affineMatrix` (`pointMatrix_eq_affineMatrix`), evaluates the universal matrix
  (`aeval_values_pointsEquiv`), and commutes `aeval` with the algebra isomorphism
  `Dynamic.affineTestEquiv k S` (`MvPolynomial.comp_aeval_apply`).
- `MatrixRepresentation.eval_eq_zero_of_rational` (main result): assume `k` is infinite and
  `IsConnectedReductive G`. If `p(ρ(g)) = 0` for every rational point `g`, then
  `p(ρ(g)) = 0` for every point `g` of `G` with coefficients in any commutative `k`-algebra `S`.

## Proof of the main result

The global function `matrixFunction p` on `G` vanishes at every rational point, by
`appTop_matrixFunction` and the hypothesis. The rational points of a connected reductive group
over an infinite field are dense (`reductiveRationalPointDensity`), and `G.X.left` is integral
(`CharacterLatticeProof.isIntegral_of_smooth`, using smoothness and connectedness), so rational
points detect global functions (`RationalDensity.rationalPointsDetectFunctions_of_dense`) and
`matrixFunction p = 0`. Pulling this back along a point `g` with coefficients in `S`
(`appTop_matrixFunction_test`) gives `p(ρ(g)) = 0`, because `Dynamic.affineTestEquiv k S` is
injective.

## Provenance (internal)

The density of rational points of a connected reductive group over an infinite field is
classical (Borel, *Linear Algebraic Groups*, 2nd ed., §18.3). The module derives the vanishing of
a polynomial identity at all points from that density, as used for algebraic identities that are
first checked on rational points.
