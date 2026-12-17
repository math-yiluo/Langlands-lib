# Kernel sums with compact support modulo the split centre

Let $G$ be affine connected reductive and locally of finite type over a number field $F$ in `Type`. Write $A=G(\mathbb A_F)$, $\Gamma$ for its rational image, and $Z=A_G$ for the canonical positive split centre. Given a character $\chi:Z\to S^1$, `KernelTest` means that $f:A\to\mathbb C$ is continuous, $f(zg)=\chi(z)^{-1}f(g)$ and the nonzero set of $f$ lies in $ZC$ for some compact $C\subset A$.

`KernelFinitenessStatement` concerns the geometric kernel
$$
K_f(x,y)=\sum_{\delta\in\Gamma} f(x^{-1}\delta y).
$$
The function `column f y` fixes the second argument. The sum has finite support uniformly for $x,y$ in any two compact sets (`FiniteKernel` with identity twist), and $K_f$ is jointly continuous. Each column is measurable, bounded on compact sets and rationally invariant, with character $\chi$ on $Z$. Each row is rationally invariant with character $\chi^{-1}$.

For any continuous group automorphism $b$ with continuous inverse and $b^{-1}\Gamma=\Gamma$, the following twisted sum also has finite support uniformly on compact sets and satisfies
$$
\sum_{\delta\in\Gamma} (f\circ b)(x^{-1}\delta b^{-1}y)= K_f(bx,y).
$$
This is `TraceFormula.twistedKernel` with twist $b^{-1}$. The convention for the second argument is that of Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §18.5, p. 487, (18.33) and the paragraph after it. The October 2026 errata, p. 4, correct only a cross-reference in §18.5. Here the kernel is used pointwise and with a possible central character. No operator trace identity is asserted.

For finiteness, project to the norm-one subgroup along the positive centre. The projection fixes $\Gamma$ by the product formula. If $x^{-1}\delta y\in ZC$, then $\delta$ belongs to the projection of the compact product of the first argument set, $C$, and the inverse of the second argument set. The rational image is closed and discrete, giving the required finite set. This is the compact-support argument of `TraceFormula.finite_twistedKernel_support` applied after projection. Local finiteness yields continuity. Reindexing by rational translations gives the two invariances, centrality gives the character factors, and reindexing by $\delta\mapsto b\delta$ gives the twisted comparison.
