# Proof of the degree bound in reconstruction

`initialTower` proves `InitialTowerStatement` using the actual Jacquet
multiplicities and the power and commutation laws for `InitialCut.retained`.

`reaches` inducts on the number $y$ of steps at the nonzero exponents
$-1,\ldots,-y$ in `ascentJacquet`. At $y=0$ the word is the $k$-th
power at exponent zero, and the result is
`TableJacquetData.Actual.reaches` for this power. For an additional
exponent, expand the intermediate class as a finite
sum. A nonzero output coefficient has a nonzero contribution from some
label of the intermediate support. If the corresponding Levi were absent,
`TableJacquetData.Count` would set its coefficient to zero. Append this
Levi to the route supplied by induction.

`balance` inducts on a route. Each Levi contributes twice the rank to
the degree drop. It preserves the family and degree parity, so selection
is unchanged. This proves the route and degree assertions together.

In `models` keep the induction family, transpositions, leading Jacquet
condition and projection from the given full models. For the ordering
condition, let $t$ be the residual label of a standard module of $p$.
Using its standard parabolic, `StandardLevi` puts $t$ in the family of
$p$ with $\deg(p)=\deg(t)+2m$ for some $m$. Since $p$ is eligible by
`balance`, the stability of the selection gives eligibility of $t$, and
$\deg(t)\leq\deg(p)$. The remaining unitary power has exponent $n=k$
if $y=0$ and $n=k-1$ in natural numbers otherwise. In either case

$$
\deg(t)+2nr_b\leq\deg(p)+2(k+y)r_b=\deg(q).
$$

The starting bound and `InitialCut.Laws.power` therefore give equality
of the two induced classes in the ordering condition. The full ordering
witness applies unchanged.

For commutation the group equality implies equality of degrees and
selection. Finally, `PacketTable.group_eq` reads the degree and family
of a table label from its key. The subtype defining the family spectrum
already records the family and parity comparisons needed for selection.
