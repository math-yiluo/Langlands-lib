# Comparing the pushouts by evaluation at a boundary

The theorem `labelTransition` proves `LabelTransitionStatement` for the full
presentation. This implements the trivial Weil cochain case of the comparison
in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
Construction 2.3.7 (p. 23), keeping representatives on the full kernel.
The source is `kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

Fix the presentation, the two torus inputs and the splitting satisfying
`IsTorusSplitting`. Assume centrality of the resulting extension. For
$n>0$ the argument compares representatives $p,p'$ killed by $n$ in the
same `HyperClass`. Their evaluations on the full kernel can differ.

Apply `hyperClass_eq` in the order $p',p$. The ratio $b=(p')^{-1}p$ has
first coordinate one and second coordinate $t\,\delta(t^{-1})$ at $\delta$.
Thus $X=(1,b)$ is a `FamilyPairs` element killed by $n$. Evaluation at $X$
gives a continuous character $\chi$ of the family cover with values in
$\mu_n$. On the full kernel it is $(x')^{-1}x$, the ratio of the two label
characters. On `toFamily` it evaluates the trivial bounded Weil pair, so it
is one. On $\sigma$ the splitting identity evaluates the ordinary torus
correspondence at the corrected cocycle. This cocycle is the coboundary of
$t$ in analytic coordinates. The fibre criterion in `J.ordinary` identifies
its character with the trivial character.

Pull back $\chi$ to the product over the torus using the first projection.
It kills the relation $(\sigma(u)^{-1},\mathrm{inl}(u))$, hence descends
continuously to a character $\mu$ of the group cover $E$. It is trivial
on both specified lifts. On product representatives of the finite pushout
use
$$
(z,e) \longmapsto (z\mu(e),e).
$$
The kernel formula carries the relation for $x$ to that for $x'$. The
quotient topology gives continuity and the inverse uses $\mu^{-1}$.
This proves existence with all four compatibilities.

For uniqueness lift a base point to $h$ in the presentation group, and
write $h=(h s(t)^{-1})s(t)$ with $t$ its torus projection and $s$ the
section. The first factor is in the simply connected kernel. Lift $t$
through the universal torus row, whose projection is surjective. The
product of the resulting two lifts has the prescribed base point. Exactness
of the finite extension now shows that agreement on those lifts and on
$\mu_n$ determines the homomorphism.
