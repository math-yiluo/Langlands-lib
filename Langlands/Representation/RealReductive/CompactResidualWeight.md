# Restriction and central sign of the residual weight

Let $\beta$ distinguish adjacent positive systems $S\cup\{\beta\}$ and $S\cup\{-\beta\}$ on a compact Cartan in a group of inner type. Assume $S$ excludes both signs of the distinguished root. Write $H_\beta$ for its compact coroot generator, $S_0$ and $S_+$ for the subsets of $S$ with zero and positive coroot evaluation, and $\mu$ for `wallResidualWeight`.

`wallResidualSign` is $\epsilon=\exp(\mu(\pi H_\beta))$. For a Harish-Chandra parameter $\lambda$, changing the positive system in the integrality condition and adding the sum of the roots of $S_+$ give analytic integrality of $\mu$. The coroot period $2\pi$ therefore implies $\epsilon^2=1$.

The equation $e^{\beta(x)}=1$ permits a decomposition $x=y+n\pi H_\beta$ with $\beta(y)=0$ and integer $n$, since $\beta(H_\beta)=2i$. On this kernel each pair exchanged by the reflection has equal values. Summing over the pairs in twice the half sum gives
\[
 \mu(y)=(\lambda-\rho(S_0))(y).
\]
All the roots of $S_0$ vanish on $H_\beta$, by imaginary-valuedness and zero coroot evaluation. Thus their factors are unchanged when passing from $x$ to $y$.

`wallKernelTerm` is the exponential of $(\lambda-\rho(S_0))(y)$ times the product of $|1-e^{-\gamma(y)}|/(1-e^{-\gamma(y)})$ over $\gamma\in S_0$. With the residual denominator nonzero, `compactWallResidualTerm_eq_kernel` applies the paired product identity from `CompactResidualPairing` to obtain
\[
 \operatorname{compactWallResidualTerm}(S,\beta,\lambda,x)=
 (-1)^{|S_+|}\epsilon^n\operatorname{wallKernelTerm}(S,\beta,\lambda,y).
\]
The calculation itself holds for any $\lambda$. The Harish-Chandra parameter hypothesis is used to prove the square of the sign is one.
