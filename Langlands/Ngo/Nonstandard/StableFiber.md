# Stable scheme realizations of arithmetic stalks

This is a derived comparison for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.6–7 and 8.8.3–8. The two directions of the local and global argument use different presentations of Frobenius. A trace function is indexed by rational points over extensions, whereas the stable counting formula for a fixed action computes powers of a single operator.

Let $X$ be separated and of finite type over the finite field $k$, with $\ell$ different from its characteristic. For a bounded constructible complex $C$ on $X$, `arithmeticStalk` takes the stalk at a finite point $x$ of the degree $i$ cohomology sheaf of its Weil realization, with local geometric Frobenius $F_{x,i}$. Put

$$
 T_x(C,m)=\sum_i(-1)^i\operatorname{Tr}(F_{x,i}^m).
$$

In Lean this is `localPowerTrace`. If $y$ is a point over the degree $n$ extension with image $x$ of degree $d$, `arithmeticTrace_eq_localPowerTrace` identifies the [trace function](PerverseTrace.md) at $y$ with $T_x(C,n/d)$. This follows term by term from `WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow` in `WeilConjectures`. For $n>0$, divisibility by $d$ makes the exponent positive. Conversely a point over $x$ exists in every degree $md$ for $m>0$, by embedding its residue field. Thus `localPowerTrace_eq_iff` equates comparison at all rational points above $x$ with comparison at all positive powers.

For an action $a$ of a commutative group scheme $G$ on $Y$ over a finite field $E$, `IsStableFiber` requires a linear isomorphism in every degree to the geometric translation invariants in compact cohomology of $Y$, conjugating $F_{x,i}$ to the [stable geometric Frobenius](StableTrace.md). This is a condition on the spaces and operators. The intended $E$ is the residue field or an isomorphic copy. No field identification is needed in the linear argument. Conjugation preserves powers and trace, so `IsStableFiber.powerTrace` gives $T_x(C,m)$ as the [stable trace of the $m$-th power](StablePowers.md), and `IsStableFiber.trace` gives the ordinary stable trace at $m=1$. Constructing the isomorphisms for a particular geometric family remains a separate input.
