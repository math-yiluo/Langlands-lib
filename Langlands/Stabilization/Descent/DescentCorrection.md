# The component power in the sum over triples

`DescentCorrectionStatement` is a conditional comparison for the expansion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.3. It tracks the positive component power on p. 789 through the calculation with the reciprocal power on pp. 828–830. It uses the normalized pairs of VII.5.1 (pp. 812–813), the triples of VII.5.3, the transfer sum of VII.5.9 (pp. 831–833) and its evaluation in VII.8 (pp. 916–922).

Fix a stable parameter $x$. Write $S$ for its fibre of normalized pairs, $A$ for the invariant coefficient at $x$, and $w(p)$ for the product of the two orders in `DescentMarking.weight` at the target pair $p$. For each admissible triple $t$ over $p$, write $T_t$ for its `contribution` with the Library's auxiliary distribution, including the outer order and both source weights. The order $m_t$ of the **source** chamber stabilizer is `order L p t`. The distribution `excess` is

$$
D_p=w(p)^{-1}\sum_{t}(1-m_t^{-2})T_t.
$$

The choice of exponent follows from `DescentScalarStatement`. With a common test and the given covering identity, multiplication by $m_t^{-2}$ recovers the reciprocal calculation of VII.5.8. The quantities $T_t$ and $D_p$ use the given expansion alone, independently of any choices of local comparisons made for a test.

The hypotheses include continuity and finite eligible fibres. For each normalized pair and test the following data are required.

* `Data.Geometry` supplies the orbit, class and level conditions used for rational descent. `Arithmetic` gives the comparison on local profiles, nonvanishing Tamagawa numbers and the eventual transfer, covering and rational coefficient identities used in VII.7–8.
* `Covering` specifies the component and chamber models, the Weyl identification, the common volume and the comparison on the simply connected cover of the centralizer. `Local` supplies these together with the finite local product laws for a row in the strict induction range. The nonstandard hypothesis `Below` concerns all smaller indices in the presentation. `NonstandardSubstitutionStatement` is used as a premise.
* The chamber, finite sum, scalar and rational descent statements used in the reduction are explicit premises.

Under these hypotheses the refined term for $p$ equals $A+D_p$, and the original expansion is

$$
A+|S|^{-1}\sum_{p\in S}D_p.
$$

Consequently the equality at $x$ in VII.3.3 for this expansion is equivalent to $\sum_{p\in S}D_p=0$. The criterion permits cancellation between distinct terms. It does not assert this vanishing, construct the comparison data, or alter the auxiliary distribution.
