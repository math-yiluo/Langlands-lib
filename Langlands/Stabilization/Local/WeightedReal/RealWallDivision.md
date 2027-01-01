# Smooth division by a product of root forms

`wallProduct l H` is the product of the real inner products $\langle\alpha,H\rangle$ for entries of the list $l$, with repetitions and with empty product one. The list is supported in a finite set $T$ of nonzero vectors in a real inner product space $E$. Regular heights for $T$ avoid all their orthogonal hyperplanes.

`RealWallDivisionStatement` considers a smooth map $N:E\times V\to F$ with $V$ a finite dimensional real normed space equipped with additive Haar measure $\mu$, and $F$ a real Banach space. For every sufficiently small regular $H$ assume the quotient
$$p_H(x)=N(H,x)/\mathrm{wallProduct}(l,H)$$
is continuous and polynomial of degree at most $d$ on every affine line after applying any continuous real linear functional. Suppose also that for fixed compact $K\subset V$, constants $b,c>0$ and a real $B$, the set of $x\in K$ with $b\leq\|p_H(x)\|\leq B$ has measure at least $c$ for every such $H$. This set may depend on $H$.

Then there is a globally smooth $W:E\times V\to F$ with
$$N(H,x)=\mathrm{wallProduct}(l,H)\,W(H,x)$$
for all $x$ and all sufficiently small $H$, including intersections of the walls. For each of these heights $W(H,\cdot)$ satisfies the same polynomial condition and is nonzero somewhere.

This estimate over the reals is motivated by the removal of denominators in Arthur, *The local behaviour of weighted orbital integrals*, §4, pp. 240–244, especially Corollary 4.3, and the use of polynomial weights in §6, pp. 252–253. It is a derived smooth division criterion. The upper bound on a positive volume set allows the polynomial sublevel estimate to control each evaluation, while the lower bound on a compact set rules out an identically zero limit. The statement makes no assertion of algebraic extension in the height variable or of the hypotheses for any particular group.
