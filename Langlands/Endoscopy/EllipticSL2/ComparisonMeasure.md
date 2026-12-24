# Haar measures for the elliptic root cover and auxiliary quotient

In the elliptic example of Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37, pp. 74–75, write \(T=E^1\) for
the norm-one torus of the quadratic extension \(E=F[\sqrt d]\).
We give compatible Haar measures for the two function spaces compared in
`Auxiliary`, following the common pullback of Kaletha, *Covers of reductive
groups and functoriality*, Proposition 4.5.1 and Remark 4.5.2. The formulas
here are derived from the explicit splitting and the topology of Hilbert 90.

Assume \(F\) is a proper nontrivially normed field of characteristic zero.
Start with a Haar measure \(dt\) on \(T\). Its total mass is arbitrary.
The cover construction also assumes `LocalClasses d`.

## Quotient by the scalar subgroup

The kernel of \(H(y)=y/\bar y\) is exactly the image of \(F^\times\).
`hilbertQuotient` gives a topological group isomorphism
\[
  E^\times/F^\times \longrightarrow T,\qquad [y]\longmapsto H(y).
\]
Continuity in the forward direction follows by descent along the quotient
projection. The inverse is continuous because \(H\) is a quotient map and
the composite of \(H\) with this inverse is the quotient projection.
`auxiliaryQuotientMeasure` transports \(dt\) back along the isomorphism.
It is Haar, and `integral_hilbertQuotient` gives the change of variables.
This fixes the measure on the quotient without choosing a measure on
\(E^\times\).

## The two lifts

`rootCoverMeasure` transports the product of \(dt\) with Haar probability
on \(\mathbb Z^\times\) by the inverse of `rootSplit`. This is Haar by the
topological group splitting. Projection to \(T\) preserves the measure
because the second factor has mass one. In particular,
`integral_rootProjection` integrates the pullback of a continuous function
with no extra scalar.

For a continuous complex function \(f\) on the cover,
`integral_rootCoverMeasure` gives
\[
  \int f(p)\,dp =
    \int_T \frac{f(\operatorname{rootSection}(z))+
                  f(\operatorname{rootSplit}^{-1}(z,-1))}{2}\,dt(z).
\]
Indeed, on the signs alone, adding a function to its translate by \(-1\)
gives the constant sum of its two values. The two integrals are equal
by invariance. Fubini now yields the formula, using compactness for
integrability and the identity of the positive lift with the section.
