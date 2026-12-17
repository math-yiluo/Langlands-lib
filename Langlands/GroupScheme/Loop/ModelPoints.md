# Integral models and ground-field loops

Let \(M\) be a group scheme over \(R=K[[t]]\) with a specified isomorphism
of its generic fibre with a group \(T\) over \(F=K((t))\). This comparison
relates the quotient by integral points in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 3.8.1, p. 48, to the loop cosets.

`sectionPositiveEquiv` identifies integral sections with positive loops
over \(K\). `rationalLoopEquiv` sends a point of \(T(F)\) through the
inverse generic identification and projects the pullback to \(M\).
Both are group isomorphisms. In each case the test scheme with coefficients
\(K\) is identified with the usual disc or punctured disc by checking
that the map on power series induced by the identity on \(K\) is the identity.

`rationalLoopEquiv_integral` proves that restriction of sections corresponds
to inclusion of positive loops. The two generic identifications cancel, and
the first projection of the base change of a section is its restriction.
Surjectivity of `sectionPositiveEquiv` then gives
`rationalLoopEquiv_mem_integral_iff`.

Given a homomorphism \(v:T(F)\to\Lambda\), `loopValuation` transports it
to loops. It preserves surjectivity and, when the kernel of \(v\) is the
subgroup of integral points, the transported kernel is the image of
positive loops. This applies in particular to a valuation homomorphism
with free abelian target.
