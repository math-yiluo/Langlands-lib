# Recovering the map of discs from the generic comparison

Let $R$ and $S$ be domains with common fraction field $F$. Fix a group
$G/F$, an integral model $M/R$, a group $H/S$ flat over $S$, and a generic
identification $i:G\simeq H_F$. Suppose a scheme map $j:H\to M$ gives the
specified generic identification of $G$ with $M_F$ after composition with
`intoModel i`. Let $t:\operatorname{Spec} S\to\operatorname{Spec} R$ be a
map whose restriction to the generic point is the given inclusion.

`model_over` proves that $j$ lies over $t$. Indeed `intoModel_over` gives
the base maps on both generic fibres. The fraction field map on spectra
is scheme-theoretically dominant and remains so on pullback along the flat
structure map of $H$. Thus the two maps to the affine scheme
$\operatorname{Spec} R$ agree everywhere by `intoModel_ext`.

Now take domains $A,B$ with fraction fields $E,L$, compatible algebra
structures along $R\to B\to L$ and $R\to F\to L$, and a `DiscSquare` $s$
identifying $A\to E$ with $B\to L$. Assume a projection
$r:\operatorname{Spec} A\to\operatorname{Spec} S$ induces on the puncture
the map through $s$ and $F\to L$. Then `disc_over` proves
$t\circ r=\operatorname{Spec}(R\to B)\circ s_{\mathrm{disc}}$
by the same dominance argument for $A\to E$ and the scalar towers.

Given $U$ over $A$ with a map $p$ to $H$ over $r$, `comparison_over`
combines these identities. The resulting `changedModel` is the lift of
$j\circ p$ to the model over $B$ by `modelLift` from `DiscGroupPoint`.
`changedModel_point` applies `modelLift_point` to compute the lift on an
$E$-point whose image under $j\circ p$ is the specified coefficient point
of $G$ in $M$ along the puncture comparison.
