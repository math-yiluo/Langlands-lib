# Orbit matching after pointwise projection

Take a nonarchimedean locally compact Hausdorff group $G$ with a countable
compact cover and closed subgroups $P\leq Q$ with $P\backslash G$ compact.
Write $I$ for smooth induction from a smooth complex representation $X$ of
$P$. A projection here means a linear map on $I$ equivariant for the relevant
subgroup. The application uses the quotient maps to Jacquet modules with the
parabolic action in which the two modulus twists cancel.

For an outer section $f$ induced from $P$, `Values X π U f` means that each
$f(g)$ is the image under $\pi$ of some vector in $I$ supported on $U$ in
$P\backslash G$. There is no initial uniformity in this choice.
`lift_range` produces a smooth choice when the values lie in the image of an
intertwiner between representations of $P$ with smooth source. Indeed, view
the section as taking values in the range, with the same open right
stabilizer, then apply `smoothInductionSurjectivity` to the surjection onto
that range. The range is smooth by descent from the source.

Let $s,t$ be open support pairs for the right $P$- and $Q$-orbits of the
same point $Pw^{-1}$, with $t$'s upper set contained in $s$'s. Assume the
stabilizer in $Q$ lies in $P$. Let $\pi,\pi'$ be projections equivariant
for $P,Q$ respectively. Suppose a map $M$ on sections carries a value
$\pi'(y)$ at $g$ to $\pi(y)$ there.

`reduce` applies the lifting argument to `project`, the restriction of
$\pi$ to the upper support space for $s$. Apply
[`match_orbit`](OrbitRegrouping.md) to this lift to produce a section from
$Q$ with values supported in the upper set for $t$. Project its values by
$\pi'$ to obtain $F$. At each $g$ the difference of the two lifts is
supported in the upper set for $s$ and vanishes at every $w^{-1}p$.
By `restriction_zero_iff_lower` it is supported in the lower set for $s$.
Its projection is exactly $(f-MF)(g)$.

When the orbit itself is open, `split_open` uses $Q=P$, $M$ the identity,
and the pair consisting of the empty set and that orbit. This splits off a
section whose values admit representatives supported on the orbit alone.
