# The geometric norm on central translations

`CentralNormStatement` gives geometric criteria for the central
compatibility conditions in `GeometricTransfer.CentralCompatibility` and
`GeometricTransfer.ArchCentralMatching`. The construction uses the torus
map of `SimultaneousTransfer.GeometricNorm` and applies to ordinary and
twisted geometric norm charts.

## Norm image and rational lifts

Let $z$ be an $F$-point of the scheme-theoretic centre of the source
group. Over the algebraic closure use the source torus inclusion $j$,
the target inclusion $j'$ and the norm chart's map $\xi$. The relation
`Image` pairs $z$ with $j'(\xi(t))$ for $j(t)=z$. The first conclusion
says that this relation is the graph of a unique group homomorphism to
the geometric points of the target group.

For a central auxiliary point $w$, `Linked` says that the image of $z$
is the base change of the projection of $w$. The assertion here concerns
such pairs. It does not assert that the norm image always has a rational
central lift.

## Translation of the norm correspondence

Write $u$ for the projection of $w$. For a linked pair,
$(u\delta,zp)$ is related precisely when $(\delta,p)$ is related.
Multiplication by $u$ also preserves and reflects relative strong
regularity, defined by the existence of a **geometric** regular norm.
Consequently translation by $w$ preserves and reflects membership in
the strong rows upstairs, and translation by $z$ identifies the rational
matching loci over the two rows. These assertions apply to empty rows
as well.

## Relative factors and scalar multipliers

At a nonarchimedean place, compatibility for linked translations is now
equivalent to invariance of the bifactor under simultaneous translation
of its two arguments.

At an archimedean place take a monoid of linked translations. Suppose
the ratio of factor values at two matches is invariant when both
matches are translated by the same monoid element. Then there is a
multiplicative function $a$ on this monoid with values in
$\mathbb C^\times$ such that translation by $i$ multiplies each factor
value by $a(i)$. With a rational matching pair this function is unique.
On an empty matching locus the conclusion selects the trivial function.
The statement concerns the algebraic multiplier. It imposes no topology
on the parameter monoid or alignment on the orbital measures.
