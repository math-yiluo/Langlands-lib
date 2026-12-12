# Haar measure on a quotient from a degree interval

`degreeWindowQuotientMeasure` restricts a measure on $E$ to the window
$0\le o(x)<m$ and pushes it forward to $E/Z$. This extends the construction
of `BaseChange.windowMeasure` to normal subgroups of locally compact Hausdorff
groups with Hausdorff quotient. The generality allows a common degree on a
cover and on its torus subgroups.

Suppose $o:E\to\mathbb Z$ is a continuous homomorphism, $m>0$ is the degree
of an element $z\in Z$, and the degree kernel in $Z$ is compact. Then Haar
measure on $E$ gives Haar measure on $E/Z$. For left invariance, translating
the inverse image of a quotient set shifts the window. Its measure is unchanged
by `BaseChange.measure_inter_degreeWindow_eq` because the inverse image is
invariant under all powers of $z$.

For local finiteness and positivity, choose a compact neighborhood $K$ of the
identity contained in the degree kernel of $E$. Its image in $E/Z$ contains
an open neighborhood of the identity. The preimage of that image intersected
with the window contains $K$ and lies in the product of $K$ with the window in
$Z$. This last window is compact by `isCompact_degreeWindow_of_ker`, since
each nonempty degree fiber is a translate of the compact kernel and only
finitely many degrees occur. The image of $K$ thus has finite positive mass,
which suffices by `Measure.isHaarMeasure_of_isCompact_nonempty_interior`.
