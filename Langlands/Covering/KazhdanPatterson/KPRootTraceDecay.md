# Decay of weighted ordinary root traces on a maximal ray

Let $F$ be a nonarchimedean local field of characteristic zero, $n>0$, and $B$ a two-block shape of positive rank $r$. Let $b$ agree on regular semisimple elements with the character of a smooth irreducible square-integrable representation of $\mathrm{GL}_r(F)$. In the Levi take any tuple $x$ of regular semisimple blocks. Write $z$ for the uniformizer scalar on the first block and the identity on the second. Put $y_j=\iota_B((z^n)^j x)$, where $\iota_B$ embeds the Levi.

`kpRootTraceDecay` proves `KPRootTraceDecayStatement`. If a complex sequence $S$ satisfies

$$
 S_j=\sum_{t^n=y_j}\Delta(t)b(t)w_j(t)
$$

whenever $y_j$ is regular semisimple, with $|w_j(t)|=1$, then $S_j$ tends to zero. The weights can vary with $j$. Here $\Delta$ denotes `kpWeylDiscriminantFactor` and the sum is formalized as a `finsum`.

The proof derives this estimate from `kpLinearJacquetDecay`, `kpContractingJacquetCharacter` and `kpContractingBlockGeometry`. The last result gives regularity of $y_j$ and containment of all its roots in the Levi for sufficiently large $j$. Multiplication by $z^j$ then identifies its roots with the fixed finite set of tuples $v$ satisfying $v^n=x$. The proof of the bijection adapts `JacquetStar.sum_roots` to arbitrary $x$, including the case of an empty fiber.

For each such $v$, the linear character comparison applies eventually to $\iota_B(z^j v)$. The half modulus in the comparison cancels the cross-block factors in the discriminant. What remains is the product of the block discriminant factors of $v$ times a normalized Jacquet value $u^j d(v)$ with $|u|<1$. Its norm goes to zero and multiplication by a unit phase preserves this norm. Summing over the fixed finite set gives the limit.
