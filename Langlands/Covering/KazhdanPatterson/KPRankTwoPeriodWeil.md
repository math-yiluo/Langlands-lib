# Cancellation of the two Haar factors

Let $F$ be a number field and $n=r+1$. Write $N$ for the determinant-norm-one adelic matrices, $\Delta$ for their rational subgroup, and $\delta_0$ for the transport to $N$ of Haar measure on the norm-one group of adelic scheme points. Let $\alpha$ be Haar measure on the positive reals under multiplication with the Borel measurable space. Use $A_\alpha$ for `ordinarySplitAverage`, $c$ for `periodHaarFactor`, and $\eta$ for Haar measure on all adelic scheme points.

`periodQuotientHomeomorph` maps $\Delta\backslash N$ to the canonical quotient. It inverts `kpTraceLinearQuotientHomeomorph` and then applies `canonicalNormOneQuotientHomeomorph`. On a representative $y$ it takes the canonical class of the scheme point corresponding to $y$. The representative identity follows by lifting $y$ to the norm-one scheme group and cancelling the two inverse maps on that quotient.

For every compactly supported continuous test $f$ on adelic scheme points, `periodHaarFactor_integral` proves

$$
 \int f\,d\eta = c\int_N A_\alpha f\,d\delta_0.
$$

Indeed the canonical Weil formula gives the integral of the canonical quotient average. The change of quotient preserves measure by `kpTraceLinearQuotientHomeomorph.preserving`. The representative formula of `quotientAverage_ordinarySplitAverage` replaces the integrand by $c$ times the quotient average of $A_\alpha f$ with counting measure. The norm-one Weil formula from `kpTraceLinearQuotientHomeomorph.compatible` evaluates the latter integral.

Assume the norm-one matrix group is locally compact and second countable, with its Borel measurable space and $\delta_0$ Haar. Let $b$ be `kpTraceLinearSplitScale F r α 1`. The split integral formula `kpTraceSplitAverage_integral` applied with constant vector $1\in\mathbb C$ gives

$$
 \int_N A_\alpha f\,d\delta_0 = b\int f\,d\eta.
$$

A real compactly supported continuous function detects the nonzero regular measure $\eta$. Viewing this function as complex valued and combining the two identities permits cancellation of its integral. Thus `periodHaarFactor_mul_splitScale` proves $cb=1$. This derives the normalization for the diagonal period directly from the Weil formulas and the Haar change of variables used in the ordinary integrated action.
