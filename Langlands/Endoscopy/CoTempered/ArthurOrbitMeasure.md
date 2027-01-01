# Calibrating a Weyl comparison on one compact orbit

`ArthurOrbitMeasureStatement` is an internal measure criterion for the
regular operators in the reduction of AGIKMS §6.2. The input consists of
two parabolics with Weyl lifts $v,w$ in locally compact Hausdorff
nonarchimedean groups $H,G$. The smaller group $H$ is second countable.
A continuous homomorphism $j:H\to G$ carries the smaller radical into
the larger. On representatives $w^{-1}=p j(v^{-1})$ with $p$ in the
larger parabolic.

Write $N$ for the smaller radical and $N'$ for the larger. Write $A,B$
for their intersections with their respective Weyl conjugates.
`OrbitData` imposes the following conditions.

* On $N$, membership of the image in $B$ implies membership in $A$.
  Every element of $N'$ lies in $B j(N)$.
* Every compact subset of $N$ lies in a compact subgroup.
* There are compact open subgroups $J\subset N$ and $K\subset N'$ with
  $j(J)\subset K$ and $K\subset B j(J)$. The two pullback quotient
  spaces have their Borel structures. In Weyl coordinates the measures
  are invariant under right translations by their respective radicals.
  The images of $J$ and $K$ have the same finite, nonzero mass.

Then $[n]\mapsto[j(n)]$ gives a homeomorphism of the Weyl domains.
Transport from the smaller pullback quotient, through that homeomorphism
and back to the larger pullback quotient preserves the specified measures.
The statement also supplies `CommonMeasure` for the comparison of spectral
lines. It imposes no equality of the spectral factors or convergence regions.
