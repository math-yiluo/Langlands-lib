# The normalized Fourier kernel for fixed local data

`KernelExistenceStatement` asserts existence and uniqueness of a function $k\colon\mathfrak g(F)^2\to\mathbb C$ satisfying [`Kernel.IsKernel`](Analysis.md). Here $F$ is a characteristic-zero nonarchimedean local field and $G$ is a connected reductive affine group scheme locally of finite type over $F$. Fix a continuous nontrivial unitary additive character, an invariant nonsingular symmetric form on the rational Lie algebra, an arbitrary Haar measure on $G(F)$, and a family of torus and quotient measures as in [`Measures`](Comparison.md). Assume `CoherentMeasures`, so the torus measures depend on the centralizer and transport by rational conjugation.

On the regular semisimple locus the defining Cartan formula is

$$
J(X,\widehat f)=\sum_T |W(G,T)|^{-1}\int_{\mathfrak t(F)} J(Z,f) k(X,Z)\,dZ.
$$

It uses the positive Fourier sign and self-dual Cartan Lie measures. The coefficient is jointly locally constant at regular pairs and separately invariant under conjugation. The extension by zero fixes the values elsewhere. Uniqueness is equality of functions on the entire product. The existence assertion also includes the absolute convergence, comparison of measures through the exponential, Weyl integration and ambient density clauses specified in `Kernel.IsKernel`. In particular it is for prescribed coherent group measures. Existence of a coherent family of measures is a separate assertion.

The regular kernel formula and uniqueness are those in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154. The ambient density and the Weyl clause retain the conversion between group measures and self-dual additive measures described in [the analytic conditions](Analysis.md), derived using J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.5–I.7, pp. 45–46, especially I.6(2). This module states the theorem.
