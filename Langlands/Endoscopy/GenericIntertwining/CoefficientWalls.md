# Recovering the wall products from local coefficients

This is a conditional route to the regularity input for AGIKMS v3 §1.7
and Theorem 1.8.1. The wall comparisons concern the common-Levi integral
in Appendix A.6, p. 151, before the translation multiplier is applied.
The calculation distinguishes the additive factorizations used in
§2.3 from the composition of an operator with its reverse. For the role
of composition and reflected adjunction compare Arthur, *The Endoscopic
Classification of Representations*, §2.3, pp. 82–83, (2.3.8)–(2.3.10)
and Proposition 2.3.1 under its induction hypotheses.

## One pair of parabolics

For \(Q,R\) with common Levi, put \(A=J_{R|Q}\), \(B=J_{Q|R}\).
`GammaTests` uses two analytic families of linear forms \(u,v\), with
\(u(0)\ne 0\). Write \(\Gamma_{QR}\) for `wallGamma` and use a superscript
minus for the opposite additive character. The inputs are the two equations

\[
c\Gamma_{QR}\,v(Af)=u(f),\qquad
c^{-1}\Gamma^-_{RQ}\,u(Bg)=v(g).
\]

Each equation may have its own connected domain containing a neighborhood
of zero. Each flat input only needs equality on a set accumulating at
a point of the corresponding domain. The two equations use the same
forms. The scale \(c\) is a fixed nonzero complex number. The test also
requires irreducibility of both induced representations and admissibility
of the source on a common set accumulating at zero.

`wallGamma_meromorphic` composes the Weil–Deligne gamma expressions with
the block exponents. With duality, nonzero slopes and negation of the
separating weights, `wallGamma_product` supplies the scalar compatibility
in `GammaTests.oppositeCoefficients`. For meromorphic entries in flat
pictures, `GammaTests.products` obtains both compositions on a dense open
set. The proof uses the uniform continuation of the test equations followed
by Schur's lemma and continuation of the resulting operator equalities.
The predicted scalar is meromorphic because `paired_product` expresses it
as a product of the two frame normalizers.

## From adjacent pairs to the spectral line

`CoefficientWalls` works over the base field. It takes signed chambers,
the distance and accumulating additive overlaps, and `GammaTests` on
each adjacent pair oriented away from the inducing parabolic. Positive
weights have nonzero slopes, centered block decompositions and opposite
pairs isomorphic to their duals. `weight` treats a negative weight by
exchanging it with its positive opposite in the source chamber, using
biduality and symmetry of `ReflectedPair`.

`toWallTests` continues the additive overlaps, then takes the appropriate
order of each opposite composition. Commutativity of the product of the
two normalizers accounts for the change of orientation. `toReflectedLine`
adds a real direction, height pictures, meromorphic entries, injective
inner product realizations and reflected adjunction on accumulating sets
for outward edges. Reflection at \(-\overline{s}\) supplies the other
orientations. This constructs the input to the ordinary and exceptional
specializations of `CoefficientGallery`. Those specializations still
require the prescribed Jacquet functionals along a signed gallery and
the comparison of the grades. The auxiliary tests here can vary from
one edge to another.
