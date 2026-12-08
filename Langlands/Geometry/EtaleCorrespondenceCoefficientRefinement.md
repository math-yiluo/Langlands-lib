# Local coefficient operators under correspondence refinement

Let \(c_1,c_2:C\to X\) be the legs of a correspondence and let \(S\) be a
diagram of étale module sheaves on \(X\) over a commutative ring.
For a map \(\pi:C'\to C\), `refinedCoefficient` pulls a coefficient
map \(v:c_2^*S\to c_1^*S\) back to the legs \(c_1\pi,c_2\pi\).
It uses the inverse-image composition isomorphisms to identify the
inverse images along the composite legs.

Given \(z:Z\to C'\), put \(y=\pi z\). The isomorphism
`refinementPointIso` identifies \(z^*(c_i\pi)^*S\) with \(y^*c_i^*S\).
The associativity of the inverse-image comparisons identifies the two
paths to the inverse image along \(c_i\pi z\). Naturality with respect
to \(v\) then makes the two coefficient maps commute with the
isomorphisms for the two legs.

Suppose \(c_1y=Fc_2y\) for an endomorphism \(F\) of \(X\) and a coefficient
map \(\phi:F^*S\to S\). The map `pointFrobeniusPath` first identifies the
source pullback with the pullback along \(Fc_2y\) and then applies \(\phi\)
along \(c_2y\). Compatibility of the inverse-image comparisons with
composition and equality of scheme maps gives the corresponding path at
\(z\). The theorem `pointOperator_refinement` combines this compatibility
with naturality in \(v\), so the point comparison intertwines the local
endomorphisms obtained by following the Frobenius path with \(v\) or its
pullback.

Whiskering this intertwining equation by sections gives one on diagrams
of modules. The lemma `trace_baseChange_limMap_eq_of_intertwines` takes
the inverse limit of such an equation and extends scalars to a field.
The induced linear isomorphism conjugates the resulting endomorphisms,
so `LinearMap.trace_conj'` gives equality of their traces.
