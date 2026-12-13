# The finite Weyl sum for translation off and onto a wall

This isolates the counting argument behind the translation formulas in
Knapp, *Representation Theory of Semisimple Groups* (1986), Chapter X,
pp. 380–381. Let $W$ act linearly, let $\Lambda_1$ have trivial stabilizer,
and let $\Lambda_0$ be the wall parameter. Write $\mu_i$ for the weights
used in the shift toward the wall, listing each index separately.

`IsUniqueWallShift` says that from $w\Lambda_1$ exactly one weight index
reaches the orbit of $\Lambda_0$, and the result is $w\Lambda_0$. This is
a hypothesis on the weights. Permutation invariance of the family reduces
it to the test at $\Lambda_1$, and the selected weight has multiplicity one.

For $\alpha$ in the wall orbit, send $w$ with $w\Lambda_0=\alpha$ to its
selected index. The inverse shift at that index sends $\alpha$ to
$w\Lambda_1$, which determines $w$ by regularity. Conversely any successful
inverse shift must be selected by the resulting translate of $\Lambda_1$.
This proves the bijection used in `card_offWallWeights`. Translation by a
fixed group element identifies the fiber with the stabilizer of $\Lambda_0$.

`sum_wallRoundTrip` first selects the shifts $-\mu_i$ off the wall and then
selects the shifts $\mu_j$ back. Only $j=i$ survives in the inner sum. If
the two coefficients multiply to one on the selected weights, every such
pair returns the original function value at $\alpha$. Thus the total is
that value times the order of the wall stabilizer. The calculation uses no
restriction on this order.
