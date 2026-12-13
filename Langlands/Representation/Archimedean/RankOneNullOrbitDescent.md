# Distribution descent in the positive null orbit chart

The chart has base coordinates \((Z,q)\) and orbit coordinates \((u,y)\)
with \(u>0\). It sends them to the central and triple coordinates
\((Z,u,(q-y^2)/u,y)\) and then to the ambient vector space using a
linear equivalence. The absolute Jacobian relative to the rearranged
linear coordinates is \(1/u\). This follows from the determinant of
`rankOneNullChart` and the identity on the central factor.

Suppose two of the distribution's infinitesimal symmetries act on
\((u,v,y)\) by the fields \((2u,-2v,0)\) and \((0,2y,-u)\),
with zero central component. In the null chart these are
\(2u\partial_u\) and \(-u\partial_y\) at fixed \(q\).
The differential identity lifts each constant orbit direction to
a smooth linear combination of these fields. The divergence identity
for the Jacobian-normalized pullback then shows that the pullback
annihilates all constant orbit derivatives.

`exists_rankOneNullOrbitFactor` applies the box factorization theorem
to obtain a distribution in \((Z,q)\). Its evaluation on the integral
of a test over the orbit box equals the evaluation of the normalized
pullback on that test.
