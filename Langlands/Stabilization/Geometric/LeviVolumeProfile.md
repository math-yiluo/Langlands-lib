# Positive volumes on a regular stable class

Let $D$ give the measures for Levi induction $I$, and assume the
unipotent radical cell statement $h$. For a point $x$ in the source
height domain of index $i$, take quotient measures $m,n$ at $x$ and
its actual image $y$. `InducedVolume` means that parabolic integration
with the transported $m$ and the radical and compact measures of $D$
gives $a$ times the orbital image of $n$, where $a>0$, and that
$$q=\Delta(y)^{1/2}a.$$
Here $\Delta$ is the modulus of the action on the radical.

For regular stable classes $\delta,\epsilon$ in the source and target,
`VolumeProfile` assigns a nonnegative real $q(b)$ to each ordinary
orbit $b$ of $\delta$. For each $b$ there must be an index, a lift,
an orbit $d$ of $\epsilon$ and measures $m,n$ as above with induced
volume $q(b)$. The measures must have orbital ratios $\alpha,\beta$
for $b,d$ respectively, with the same two complex units for all $b$.

`LeviVolumeProfileStatement` assumes regular normalizations, the
statements for alignment and its geometric prerequisites, rational
radical conjugation, strong regularity along the radical, regular
matching and the three conjugacy and single orbit measure statements.
If $\delta$ meets $\epsilon$ under induction, every pair with the
specified orbital ratios gives an orbit match and admits an induced
volume. The local counts agree and there exists a volume profile for
some $\alpha,\beta$.

This separates the measure comparison in Arthur, *A stable trace
formula I. General expansions*, §1, pp. 16–22, (1.4), (1.6), (1.7),
from the choice of regular orbital bases. Constancy of $q$ across
ordinary orbits is a further condition.
