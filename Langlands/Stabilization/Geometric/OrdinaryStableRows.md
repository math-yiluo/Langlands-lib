# Stable level expansion on an entire semisimple part

`OrdinaryStableRowsStatement` is a consequence of James Arthur, *A stable
trace formula I. General expansions*, §8, (8.7), and §10, Proposition 10.3(b)
and Corollary 10.4. It prepares the coefficients for comparing choices of
hyperspecial subgroups on a fixed stable semisimple part.

Fix a quasi-split group and a part $p$ at $V$ with
$V_{\rm ram}\cup V_{\rm fund}\subseteq V$. Use the ordinary family,
level systems and local hypotheses of `OrdinaryLevelInductionStatement`
on a collection closed under the proper auxiliary groups. At each
immediate auxiliary setting assume product support with stable first
factor and the elliptic comparisons for that setting and its proper
Levis. These are also required at the specified setting. `StableFactors`
is the additional local product condition for the second factor at that
setting. For sufficiently large $S$, if the product $\delta\ell$ belongs
to the stable basis on $S$, its bounded factor $\ell$ belongs to
$L(G_S^V)$. The condition concerns basis membership alone.

Then Global Theorem $1'$ holds in the sense of `GlobalOnePrime`.
For each $p$ there is a single threshold for $S$ such that every
extended coordinate $\delta$ over $p$ satisfies

$$
b^G(\delta)=
\sum_{\ell\in L^V_{\rm ell}(G,S)}
 b^G_{\rm ell}(\delta\ell)\,\sigma_S^V(\ell,u_S^V)
+\sum_{M\ne G}\frac{|W_0^M|}{|W_0^G|}
  \operatorname{stableTerm}_M(\delta).
$$

Here $\sigma_S^V(\ell,u_S^V)$ denotes the value of the bounded
distribution on the unit. The first term is `stableUnitRow`.
The proper terms use adjoint restriction, the functions $s_M^G$ of the
level system and the stable domain mask in `OrbitalLevis.stableTerm`.
The statement also gives the vanishing of every residual coordinate
outside the stable basis.

Two extensions of the formula matter here. In (8.7) the bounded index
initially ranges over the extended set. On products with nonzero elliptic
coefficient, admissibility and Global Theorem 1 force the product to be
stable, so the second-factor condition permits the displayed restriction.
Also (10.11) is initially stated on the induced extended domain. Outside
that domain the residual coefficient vanishes by support, the full
term vanishes by the product preimage condition, and the proper terms
vanish by the domain mask. This is why the same formula is available for
all coordinates in a comparison of residual blocks.
