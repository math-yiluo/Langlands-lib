# Weyl integration with an invariant density

Let $G$ be connected reductive over a nonarchimedean local field $F$ of characteristic zero. Fix a unitary additive character, an invariant pairing, group Haar measure and coherent centralizer measures as in [Analysis](Analysis.md). Write $dX,dZ$ for the self-dual measures on the Lie algebra and on each Cartan. The factors $a,b(Z)$ convert them into the measures corresponding to the group measures under exponentiation.

`WeylStatement` asserts ordinary Weyl integration for Schwartz–Bruhat tests $f$ and the following extension. Let $h$ be conjugation invariant, zero off the regular semisimple locus and locally constant at every point of that locus. If $fh$ is absolutely integrable for $dX$, then

$$
\int f(X)h(X)\,dX
=\sum_T\frac1{|W(G(F),T)|}\int_{\mathfrak t(F)}
\frac{b(Z)}a\,|D^G(Z)|_F^{1/2}\,J_G(Z,f)\,h(Z)\,dZ .
$$

The sum uses any Cartan transversal. On each Cartan the integrand is absolutely integrable. The ordinary clause omits both occurrences of $h$. Neither clause requires any assumption on the Fourier kernel.

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46, gives the Weyl formula in exponential measures. One half-discriminant is included in $J_G$. Dividing the formula by $a$ and converting the Cartan measures produces $b(Z)/a$. The extension uses the invariance of $h$ to take it outside each orbital integral and requires the formula for integrable products, since a Fourier density can be singular along the complement of the regular locus. The independent measures follow Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–155.
