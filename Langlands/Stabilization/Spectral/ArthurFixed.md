# Arthur's ordinary component at a fixed label

`ArthurFixedStatement` compares the proper part of the Library's
`NormalizedDiscrete.coefficient` with the grouped sum in Arthur,
*The Endoscopic Classification of Representations*, §3.1,
(3.1.1)–(3.1.2), p. 124. The comparison is for trivial characters
and uses `ordinaryDatum.normOneSlice` at height zero.

## Normalization

The coefficient follows Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206, with a
correction to the Weyl factor. Write $w(M)=|N_{G(F)}(M)/M(F)|$ and
$D(w)=|\det(w-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$. For one Levi per
rational conjugacy class, p. 1205 prints $w(M)D(w)$. Both `coefficient`
and `ProperFamily.mwSum` use the reciprocal order, giving
$$
\frac{D(w)}{w(M)}
=\operatorname{orbitSize}(M)\frac{|W_0^M|}{|W_0^G|}D(w).
$$
The right side groups Arthur's weights for the semistandard Levis in
one orbit. See [ProperCoefficient](ProperCoefficient.md) and the results
`leviWeylCount` and `properCoefficient`. For the ordinary split torus in
$GL_2$ the two factors $1/2$ give $1/4$. The separate central determinant
of p. 1206 is one in the ordinary case.

## The selected operator identity

Fix an induction datum, height coordinates and an ordinary `ProperFamily`.
Assume either a relative simple system with one root or
`CanonicalDiscreteTraceClass` for each inducing Levi. The assertion
supplies the proper inputs and finite index structures uniformly for all
levels, finite sets of places, labels and families of restricted tests.
It includes realization of the transfer and standard maps and integrability
of the Fourier traces.

For each regular pair use the transported parabolic $Q=wP$ as Arthur's
base, write $T$ for translation from $P$ to $Q$ and put $M_0=M_{P|Q}(0)$.
The selected compressions of $\rho_P(f)M_0T$ and $TM_0\rho_Q(f)$ are
trace class with equal trace. Multiplying by the rational orbit sizes and
Arthur's Weyl and determinant factors thus gives the same sum in either
order. This `arthurSum` equals the integral of `ProperFamily.mwSum`
with the weight above for every realization satisfying `Realizes` and
`Standard`.

The coefficient satisfies `DiscreteTermSeparation` with this proper sum,
the canonical integrated action on the slice, identity twist and
`levelSelectedParts` at the given label. The statement isolates the
component comparison of `ArthurSeparationStatement` using fixed-label
separation. It requires no count of the ambient spectrum and makes no
claim of convergence over different infinitesimal characters.
