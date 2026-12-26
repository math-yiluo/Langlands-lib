# Proof of the comparison for unit root values

`unitCorrection` proves `UnitCorrection`. It combines the three ratio
calculations of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.9(7)–(9), pp. 212–213, into one argument for
the union $T\cup U$ of the scaled and ordinary roots on $a$. The four
conclusions are proved in order: unit ratios on rays, equality of the two
correction families near one, equality of the general-position filters, and
equality of the corrected limits. The only analytic input is
`rationalCharacterLaws`, the proof of `RationalCharacterLaws`.

## Ratios on a ray

`to_ordinary` expresses a scaled restriction as a positive rational unit
multiple of an ordinary restriction: the factor is $B(\alpha)^{-1}$, a unit
by hypothesis. `to_scaled` supplies a scaled root on every ordinary ray.

The lemma `ratio` proves the first conclusion. If $y=qx$ with $q>0$ and
$x,y\in T\cup U$, write $x=s\beta$ and $y=t\gamma$ with $s,t$ positive
rational units and $\beta,\gamma\in U$. The latter two roots are on the same
positive rational ray. By the interval hypothesis they are $n\delta$ and
$m\delta$ for one $\delta\in U$ and integers $1\le n,m\le 6$. Cancelling the
nonzero vector $\delta$ gives $qsn=tm$ in $\mathbb Q$. The lemma
`small_unit` shows that $1,\dots,6$ are units of $F$: their valuation is one
because they are prime to the residue characteristic $p>6$, and the
normalized absolute value is one on valuation units. Applying the
normalized absolute value to $qsn=tm$ therefore gives $|q|_F=1$.

## Products and walls

The lemma `bases` applies the last identity of `rationalCharacterLaws`,
$\mathrm{base}(q\chi)=|q|_F\,\mathrm{base}(\chi)$ near one, to each pair
$x,y=qx$ on a common ray in $T\cup U$. If the restriction of $x$ to $b$ is
zero, so is that of $y$, and the two bases coincide. Otherwise both
restrictions lie in $X$; the homogeneity hypothesis on $\chi$ gives
$\chi(qx)=q\chi(x)$, and the unit ratio from `ratio` makes the two bases
equal near one. Finiteness of $T\cup U$ gives a single neighborhood of one
for all pairs.

`product` rewrites the product of exponentials in `centralizerProduct` as
one exponential of a sum over the roots, expanding each projected
coefficient over the fiber of restriction. The multiplier `factor` of a
root is zero unless its restriction is positive for the parabolic, and is
otherwise $i\log$ of the base of its restriction. Both positivity
(`pos_scale`) and, at a point of the neighborhood from `bases`, the base
are constant on each positive rational ray. The lemma `compare` groups the
two sums by the finite set of distinct rays of $T\cup U$ (`ray_iff`
identifies the ray of a root with its fiber). The contribution of a ray then
depends only on the sum of the coefficient vectors along it, so the equality
of those sums for $(T,\rho)$ and $(U,\tau)$ gives equality of the families
for every parabolic and spectral parameter. This is the second conclusion.

Finally `off_walls` transfers nonvanishing of the bases in each direction,
using `to_scaled` from $U$ to $T$ and `to_ordinary` from $T$ to $U$. The
two general-position sets therefore agree near one and determine the same
neighborhood filter at one; this is the third conclusion. The corrected
sums are eventually equal on this filter, so their image filters, and hence
the `limUnder` values defining `correctedLimit`, coincide.
