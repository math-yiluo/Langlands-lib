# Geometric points and reciprocal tuples

The [coordinate evaluation](RootOrbitPoints.md) from the geometric
points of the orbit torus to the geometric norm kernel is bijective.
This identifies the two coefficient groups for the symmetric orbit
calculation in Kottwitz–Shelstad, *On splitting invariants and sign
conventions in endoscopic transfer*, §3.4, pp. 7–8.

Choose one positive embedding per opposite pair. An anti-invariant
integer function is the linear combination of the signed generators
with its values at the positive embeddings as coefficients. It suffices
to check this at positive embeddings, where the generators are the
coordinate vectors. Thus two points with the same tuple agree on every
character and coincide because the torus splits over the separable
closure.

Conversely `tupleValues` uses those coefficients as exponents on a
reciprocal tuple. On the positive generators this gives the prescribed
coordinates. On the others the sign reversal gives their inverses.
Existence of a point with the resulting character values on the split
torus proves surjectivity. `pointEquiv` packages the bijection as a
group isomorphism. Equivariance of the inverse follows from that of
the original evaluation.
