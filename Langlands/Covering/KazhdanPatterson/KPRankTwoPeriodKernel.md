# The ordinary geometric kernel on a cutoff

For the general linear group of degree $r+1$ over a number field $F$, let $N$ be the determinant-norm-one adelic matrices and $\Delta$ their rational subgroup. On $\Delta\backslash N$, `ordinaryPeriodMeasure` is the transport of the norm-one rational quotient Haar measure via `kpTraceLinearQuotientHomeomorph`. Its two basic properties follow from the corresponding transport lemmas in `KPTraceLinearMeasure`.

* The change of variables $j$ of `KPRankTwoPeriodWeil` carries this measure to canonical quotient measure.
* It satisfies the Weil formula with transported norm-one Haar measure and counting measure on $\Delta$.

Use the Borel structures and the hypotheses on the norm-one group and its measure from `periodHaarFactor_mul_splitScale`. Write $b$ for `kpTraceLinearSplitScale F r α 1` and $A_\alpha f$ for the split scalar average of a compactly supported continuous adelic test. For $q=\Delta y$, `ordinaryPeriod_kernel` proves

$$
 b\,\operatorname{canonicalPeriod}(f,j(q))
 =\sum_{\gamma\in\Delta} A_\alpha f(y^{-1}\gamma y).
$$

The right hand side is `twistedKernelDiagonal` for the identity homomorphism. After evaluating the canonical period on the representative $y$, the two Haar factors cancel by `periodHaarFactor_mul_splitScale`. Discreteness of the rational subgroup and compact support of the split average give finite support of the summands at $y$ by `hasFiniteSupport_twistedKernel_terms`. The subgroup is countable by second countability and discreteness. The counting integral therefore equals this sum.

For any cutoff set $C$ in the canonical quotient, `ordinaryPeriod_cutoff` gives the corresponding integral identity over $C$ on the left and $j^{-1}C$ on the right. This follows by measure preservation under the quotient homeomorphism and pointwise equality of the integrands. It is an equality of total Bochner integrals and requires no global integrability assumption on the diagonal.
