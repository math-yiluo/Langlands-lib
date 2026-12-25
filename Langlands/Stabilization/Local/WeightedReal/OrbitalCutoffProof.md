# From individual heights to the projected support

`orbitalCutoff` proves `OrbitalCutoffStatement`, the fixed-measure cutoff
argument for Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, V.1.2–3. Write \(B_b\) for multiplication by a height
cutoff on either test manifold.

## Locality

For a compact set inside an open subset of a finite-dimensional manifold,
first insert a compact neighborhood between them and then take a smooth
function equal to one near the set and zero outside the neighborhood.
This gives `cutoff_inside`.

If a test \(f\) vanishes near the support of \(\delta\), every point of
the compact topological support of \(f\) has a neighborhood on which all
tests are killed by \(\delta\). At each such point choose a smooth compact
cutoff \(b_i\) with nonzero set inside the neighborhood and value one near
the point. Finitely many of the sets \(\{b_i=1\}\) cover the support.
Replacing a test \(g\) by \(g-b_i g\) does not change its evaluation and
removes the part of its nonzero set in \(\{b_i=1\}\). Induction on this
finite cover gives `zero_near_orbitalTestSupport`.

## Support and multiplication on the span

By induction on the span, each \(\delta\) has some finite set \(s\) of
heights such that \(\delta B_b=0\) whenever \(b\) vanishes on \(s\).
If \(K(y)\) lies outside \(s\), take a cutoff one near \(K(y)\) supported
away from \(s\). Every test in a sufficiently small neighborhood of \(y\)
is fixed by this cutoff and hence killed by \(\delta\). This bounds the
projected support by \(s\).

The two scalar transformation laws on each generator give
\(\delta B_b\) in the span and
\(J(\delta B_b)=J(\delta)B_b\), again by induction. For a cutoff one near
the projected support of \(\delta\), locality shows \(\delta B_b=\delta\).
Thus \(J(\delta) B_b=J(\delta)\). This step allows heights in the auxiliary
set \(s\) that disappear by cancellation to be omitted.

## Extension

Choose one such cutoff for each \(\delta\) and compose its coordinate in
`cutoffFamily` with \(J(\delta)\). The coordinate is continuous by the
induced topology. Continuity of \(J(\delta)\) follows from that of the
generators by linearity. To compare two choices, apply the other cutoff
to each compact test. Both evaluations are unchanged, and the two
multiplications commute. Thus the formula works for every admissible
cutoff and determines the extension uniquely. A common cutoff around the
finite union of the projected supports involved in an addition or scalar
multiplication proves linearity of the assignment.
