# Prime-to-p powers on a pro-p subgroup

`proPPower` proves `ProPPowerStatement` from
[`ProPIsogeny`](ProPIsogeny.md). In a Hausdorff topological group, let
$U$ be a pro-$p$ subgroup in the sense of `Langlands.Cohomology.IsProPSubgroup`.
For $\gcd(p,n)=1$ the function $x\mapsto x^n$ maps $U$ bijectively onto itself.
The argument allows noncommutative groups and does not require $U$ to be open.

The key point is that open normal quotients detect membership in closed
subsets of $U$. The induced topology on $U$ is Hausdorff, compact and totally
disconnected. If $x$ is outside a closed set $S$, the open set of $z$ with
$xz\notin S$ contains the identity. By
`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` it contains an
open normal subgroup $N$. Thus no $y\in S$ can have the same image as $x$
in $U/N$, since that would give $x^{-1}y\in N$.

Each such quotient is a $p$-group by the pro-$p$ hypothesis, so
`IsPGroup.powEquiv` makes its $n$-th power function bijective. If $a^n=b^n$
in $U$, injectivity in every quotient puts $a$ in the closed singleton
$\{b\}$. For surjectivity take $S$ to be the range of the power function on
$U$. This range is compact by continuity and hence closed. For every $x\in U$
and every $N$, choose an $n$-th root of the image of $x$ and lift that root
to $y\in U$. Then $y^n\in S$ has the same image as $x$. The closed-set
criterion gives $x\in S$, without needing compatible choices of roots.
Finally subgroup powers agree with ambient powers, giving the stated
`Set.BijOn`.
