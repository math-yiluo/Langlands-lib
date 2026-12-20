# Rational classes in the kernel on a compact cutoff

Let $\sigma:A\to G$ be an injective homomorphism with image $\Gamma$. For a complex test $u$ on $G$, `rationalClassKernel` selects from the diagonal kernel the terms in one conjugacy class $D$ of $A$. Its value at $p\in\Gamma\backslash G$, using the chosen representative $g$ of $p$, is

$$
 K_D(p)=\sum_{x\in D} u(g^{-1}\sigma(x)g).
$$

The set `rationalClassSupport` consists of those $D$ for which at least one $x\in D$ has some ambient conjugate of $\sigma(x)$ where $u$ is nonzero. All other class kernels vanish identically.

For $D$ represented by $\delta$ and $Z$ the centralizer of $\sigma(\delta)$ in $G$, `rationalClassKernel_eq_series` identifies $K_D$ with `rationalOrbitSeries` for the function $Zg\mapsto u(g^{-1}\sigma(\delta)g)$. For each $x\in D$, choose a conjugator $k\in\Gamma$ with $k^{-1}\sigma(\delta)k=\sigma(x)$. Two conjugators give the same conjugate exactly when their left $(\Gamma\cap Z)$-cosets agree. Injectivity of $\sigma$ and the image hypothesis therefore give a bijection of $D$ with these cosets in $\Gamma$.

For a locally compact second countable Hausdorff group with discrete $\Gamma$ and $u$ continuous of compact support, `hasSum_rationalClassKernel` groups the pointwise kernel sum by class. Only finitely many rational elements contribute at a fixed point. By the periodization identity and compact cutoff unfolding each $K_D$ is integrable on a compact cutoff $C$ for a quotient measure $\nu$ compatible with two-sided Haar measure and counting measure. If the class support $S$ is finite, `integral_eq_sum_rationalClassKernel` gives

$$
 \int_C K(p,p)\,d\nu(p)=\sum_{D\in S}\int_C K_D(p)\,d\nu(p).
$$

The finiteness lemma `finite_rationalClassSupport` applies for $A=\mathrm{GL}_n(F)$ over a number field when a continuous homomorphism $P:G\to\mathrm{GL}_n(\mathbb A_F)$ carries $\sigma$ to the usual rational embedding. The compact image under $P$ of the closed support meets only finitely many rational classes up to adelic conjugacy, by `generalLinearCompactClassFiniteness`. Thus the same finite set of rational classes suffices for every cutoff.
