# The limit separating an infinitesimal character

Arthur, *A stable trace formula III. Proof of the main theorems*, §4,
Proposition 4.2, (4.3)–(4.6) on pp. 48–53 and the limits on pp. 60–61.
`Multiplier.separate` proves the analytic separation common to both parts.

## Data

Use $\Omega$ for the orbits in the strip $\mathfrak h_u^*(r)/W_\infty$
and `height` for $\|\operatorname{Im}\omega\|$. The target orbit is $\nu$.
The function $\beta$ represents the transform of the first multiplier.
It is one at $\nu$, has norm strictly below one at every other orbit,
and becomes uniformly small at large height. The power $\beta^m$ represents
the transform of the convolution power. The argument does not require
$\beta$ to be real.

For each positive cutoff $R$ the two truncations have the form
$$
 \operatorname{discrete}_m=\sum_{\omega\in A(R)}c(\omega)\beta(\omega)^m,
 \qquad
 \operatorname{levi}_m=\sum_{j\in B(R)}\int_Y D_j(y)\beta(\gamma_j(y))^m\,d\mu(y).
$$
The finite index sets are independent of $m$. Include $\nu$ in $A(R)$
when its height is at most $R$, allowing zero coefficients. In (4.3) the
coefficient is the difference at $f$ in (4.1). For the stable comparison
it is the value at $f$ in (4.2). The terms of (4.4) or (4.6) use the
integral formulas of Lemma 4.3 with their constant weights absorbed into
$D_j$. Here $Y$ is the parameter space, $\gamma_j$ the parameter map, and
$\mu$ gives singletons measure zero. Each $D_j$ is integrable and each
$\beta\circ\gamma_j$ is almost everywhere strongly measurable.

The remaining input is the global multiplier estimate for the difference
of the two sums. For positive integers $m$ and each positive upper bound
$U$ on $|\beta^m|$ at heights at least $R$, the norm of the difference is
at most $C\exp(mb)U$ with $b>0$. In the notation on p. 49, $b=kN_1$.
Using any such bound avoids a convention about the supremum on an empty tail.

## Proof

`discrete_limit` takes the limit in a finite sum. Every term except the
target decays by the strict norm inequality. For `levi_limit` it suffices
that each fibre above the target be null. In `separate` this follows from
finiteness of the fibres. `finite_fibre` proves the latter for an injective
map followed by passage to a finite orbit, as for translation of the proper
Levi parameter followed by the Weyl quotient. Away from that fibre,
`integral_mul_pow_tendsto_zero` applies dominated convergence with majorant
$\|D_j\|$. The finite sum of integrals therefore tends to zero.

Choose $R$ once so that $R\ge 1$, the target is included, and the tail of
$|\beta|$ is bounded by $\exp(-2b)$. Taking $U=\exp(-2b)^m$ bounds the error
by $C\exp(-b)^m$. `error_limit` proves convergence to zero by squeezing.
The difference has both $c(\nu)$ and zero as limits, hence $c(\nu)=0$.

The strip support, existence of the multiplier, precise spectral expansions,
measure and parameter identifications, and global estimate are inputs to
this argument. The conclusion here concerns the supplied truncated formulas.
