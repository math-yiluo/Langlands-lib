# Finite elliptic summands

The starting point is Arthur, *A stable trace formula I. General
expansions*, §7, pp. 94–95, (7.3)–(7.4), and the use of the elliptic
coefficients of the Levis in §10, pp. 139–141. The purpose of the
construction is to retain each auxiliary stable coefficient separately
when taking a linear image of the elliptic distribution.

Fix a semisimple part $p$. `EllipticSummand p` is the disjoint union of

* the support of the lower elliptic coefficients on pairs mapping to $p$,
* the support of the residual in the extended endoscopic basis at $p$.

These are finite by the definition of `CoefficientFamilies` and the use
of algebraic bases. `summandCoeff`, `summandWeight` and `summandIndex`
record the coefficient, the endoscopic weight and the extended basis
index, respectively. The residual has weight one. The first set retains
multiplicities even if two pairs have the same image. `properSum_eq_sum`
permits summation over any finite superset of that support. This is useful
where an old coefficient vanishes by cancellation of several terms at a
larger set of places.

`map_ellipticVector` expresses the image under any complex linear map as
the sum of these weighted coefficients times the images of the associated
basis vectors. Its proof adds the proper sum and the residual, using the
basis expansion of the latter. This identity needs no comparison theorem.

On the unipotent part, `UnipotentComparison.stableSummand` and
`UnipotentComparison.summandSource` assume the unipotent conclusions of
*A stable trace formula III. Proof of the main theorems*, §9, pp. 130–131,
at the level of this distribution, together with `EllipticInputs` and
`CoefficientRecursionStatement`. In the non-quasi-split case,
`UnipotentResidual` gives zero residual by evaluation on every test. In
the quasi-split case, the support bound puts every residual term in the
extended elliptic domain, where unipotent comparison forces stability.
Each proper term has an admissible stable auxiliary source by the lower
support bound. Thus the second set only contributes distinguished stable
terms for quasi-split groups. These results classify the sources before
any change of level. Transfer of the individual terms between levels
requires additional identities.
