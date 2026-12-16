# Strict contractions on compact additive filtrations

`IsSeparatedCompactFiltration J` asks that the additive subgroups $J_n$
be compact, descending and have intersection zero. This condition is useful
for inverting the divisors and changing coordinates in the congruence
neighborhoods of `HermitianCongruenceLift`. It does not require the subgroups
to be open in the ambient group.

In a Hausdorff topological abelian group, `fixedPoint` treats a continuous
self-map of $J_0$ given by an ambient continuous function $f$. If differences
in $J_n$ give image differences in $J_{n+1}$, there is a unique fixed point.
The closed sets of points satisfying $f(x)-x\in J_n$ inside $J_0$ are nested.
They are nonempty by iteration from zero, so compactness gives a point in
their intersection. Separation proves the equation and uniqueness.

`bijOn_add` applies the fixed point argument to solve $x+f(x)=y$ by a
correction to $y$ in $J_0$. This works on any additive subgroup containing
$J_0$ if $f$ takes it into $J_0$ and improves precision there.

In a Hausdorff topological ring `exists_inv_correction` treats $u+w$ with
$u$ a unit and $w\in J_0$. Write $b=u^{-1}$. Left multiplication by $wb$ and
right multiplication by $bw$ must take $J_n$ into $J_{n+1}$. The fixed point
equations $z=-w-wbz$ and $t=-w-tbw$ yield a right inverse $b+bzb$ and a left
inverse $b+btb$, which coincide. The argument uses only compactness and the
ring identities, so it applies to noncommutative rings.
