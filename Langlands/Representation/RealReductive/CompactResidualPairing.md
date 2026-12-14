# Reflection pairs in the residual denominator

Let $S\cup\{\beta\}$ and $S\cup\{-\beta\}$ be adjacent positive systems on a compact Cartan in a group of inner type, with neither sign of $\beta$ in $S$. Write $c(\gamma)$ for evaluation on the coroot of $\beta$. The sets `wallOrthogonalRoots` and `wallPairedRoots` are the subsets $S_0$ and $S_+$ of $S$ where $c$ is zero and strictly positive, respectively. Define `wallResidualWeight` by
\[
 \mu=\lambda-\rho(S\cup\{\beta\})+\sum_{\gamma\in S_+}\gamma.
\]
For $x$ with $e^{\beta(x)}=1$ and nonzero residual denominator, `compactWallResidualTerm_eq_orthogonal` gives
\[
 \operatorname{compactWallResidualTerm}(S,\beta,\lambda,x)=
 (-1)^{|S_+|}e^{\mu(x)}\prod_{\gamma\in S_0}
 \frac{|1-e^{-\gamma(x)}|}{1-e^{-\gamma(x)}}.
\]

To see why the reflection preserves $S$, test $\gamma-c(\gamma)\beta$ on a defining vector of the chamber containing $\beta$ if $c(\gamma)\le 0$, and on one for the opposite choice of $\beta$ otherwise. Its imaginary part is positive in the chosen chamber. The exceptional root there cannot be the reflected root because reflection interchanges $\beta$ and $-\beta$. Reflection negates the coroot evaluation, so `wall_product_pair` partitions the product into fixed factors and pairs indexed by $S_+$.

The Cartan integers and the period at $x$ give identical exponentials on each pair. Since $\gamma(x)$ is imaginary and $d=1-e^{-\gamma(x)}$ is nonzero, the two phase factors multiply to $\overline d/d=-e^{\gamma(x)}$. Their product gives the sign and the shift in the displayed formula. The original half-sum exponential has modulus one and contributes $-\rho$ to the exponent.
