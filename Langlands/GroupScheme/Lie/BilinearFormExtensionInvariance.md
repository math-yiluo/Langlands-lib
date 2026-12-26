# Invariance of extended bilinear forms under all points

This module concerns an affine group scheme `G` locally of finite type over a field `k`, a
bilinear form `B` on its Lie algebra `Additive (lieKernel G k)`, and the extensions
`formExtension B A` of `Langlands.GroupScheme.Lie.BilinearFormExtension`. The adjoint action of
the points with coefficients in `A` is written in the adjoint representation
`adjointRepresentation (finiteCoordinates G)`, whose matrices act on the natural finite
coordinates by `adjoint` (`adjointRepresentation_affineAction`).

## Declarations

- `finiteCoordinates_lieCoordinateBasis`: the coordinates of `lieCoordinateBasis G A i` are
  `Pi.single i 1`.
- `formExtension_adjoint_lieCoordinateBasis`: for a point `g` with coefficients in `A` and its matrix
  `M` in the adjoint representation, the extension evaluated on the adjoint images of the `i`-th
  and `j`-th basis vectors is `∑ a, ∑ b, M a i * Q a b * M b j`, where `Q` is the image of
  `gram B` in `A`.
- `formExtension_adjoint_iff`: `formExtension B A` is invariant under `adjoint G A g` if and only
  if `Mᵀ · Q · M = Q` entrywise.
- `invariancePolynomial B i j`: the polynomial `∑ a, ∑ b, X (entry a i) * C (gram B a b) *
  X (entry b j) - C (gram B i j)` in the matrix entries, with coefficients in `k`.
  `aeval_invariancePolynomial` gives its value at a matrix `M` over `A`: the `(i, j)` entry of
  `Mᵀ · Q · M - Q`.
- `formExtension_adjoint` (main result): let `k` be infinite and `G` connected reductive. If `B`
  is invariant under `adjoint G k g` for every rational point `g`, then for every commutative
  `k`-algebra `A` and every point `g : Lie.AffinePoints G A`, the extension `formExtension B A` is
  invariant under `adjoint G A g`.

## Proof of the main result

By `formExtension_adjoint_iff` it suffices to show that every `invariancePolynomial B i j`
vanishes at the matrix of `g`. At the matrix of a rational point it vanishes, by
`formExtension_adjoint_iff` over `k` together with `formExtension_self` and the invariance of
`B`. The polynomial has coefficients in `k`, so `MatrixRepresentation.eval_eq_zero_of_rational`
(from `Langlands.GroupScheme.Rational.RationalPolynomialVanishing`, which uses the Zariski density
of the rational points) makes it vanish at the matrix of every point with coefficients in `A`.

## Provenance (internal)

The argument is the classical one: a polynomial identity that holds on a Zariski-dense set of
rational points holds on the whole group (Borel, *Linear Algebraic Groups*, 2nd ed., §18.3, for
the density). Here it is applied to the identity expressing invariance of a bilinear form in a
matrix form of the adjoint representation.
