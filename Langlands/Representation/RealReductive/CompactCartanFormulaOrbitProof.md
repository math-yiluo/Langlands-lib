# Determining the compact Weyl orbit from the character formula

`Langlands.RealReductive.compactCartanFormulaOrbit` proves
`CompactCartanFormulaOrbitStatement`. For regular parameters, equality of
the two prescribed functions at all regular points of the compact Cartan
is equivalent to conjugacy of the parameters under its compact Weyl group.
The calculation uses the character formula of Harish-Chandra, *Discrete
Series II* (1966), printed pp. 96, 99, and Knapp (1986), printed pp. 310,
436, in the form encoded by `IsDiscreteSeriesCharacterFormula`. It uses
regularity and the given formulas directly. The analytic integrality
hypotheses need no separate application.

Write \(P\) for the positive roots determined by \(\lambda\). At a regular
point \(g=\exp X\) the root space action identifies each negative root
character with \(e^{-\alpha(X)}\). Multiplying by the exponential of the
half sum gives
\[
 \Theta(g) D_P(X)=(-1)^q\sum_{w\in W} d(n_w)e^{(n_w\lambda)(X)},
 \qquad D_P(X)=\prod_{\alpha\in P}(e^{\alpha(X)/2}-e^{-\alpha(X)/2}),
\]
where \(n_w\) are arbitrary representatives and \(d\) denotes the determinant
on the Cartan subalgebra. Regularity makes each factor nonzero. Negation
pairs the two differences between positive systems, hence
\(D_Q=(-1)^{|Q\setminus P|}D_P\).

If \(\nu=n\lambda\), the positive system for \(\nu\) is \(Q=nP\).
The inclusion of the identity component into the norm-one group takes
\(n\) into its identity component, so the determinant formula in
`EllipticCartanWeylSignProof` gives \(d(n)=(-1)^{|Q\setminus P|}\).
Right multiplication by \(n\) permutes the cosets and contributes that
same sign to the numerator by multiplicativity of the determinant.
Exponential surjectivity and cancellation of the denominator give equality
on the regular part of the Cartan.

Conversely, choose a regular direction separating all distinct forms in
the two finite orbits. On the punctured line near zero the exponential
is regular. Equality of the character values and the denominator sign
rule give a vanishing exponential sum indexed by two copies of the Weyl
group. By `ExponentialIndependence` the total coefficient at the frequency
of \(\nu\) must vanish. If no translate of \(\lambda\) equals \(\nu\),
only stabilizers of \(\nu\) contribute. Their determinants are positive
by the stabilizer calculation used in `CompactCartanCharacterNonvanishingProof`,
and the identity contributes. This contradiction proves conjugacy.
