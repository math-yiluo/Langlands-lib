# Normalized descent for a stable parabolic

`PrincipalCuts.exists_descent` constructs the [descent data](LocalPrincipalTerms.md)
for a continuous involution $\theta$ of a second countable nonarchimedean
local group $G$. It takes an embedding $i:M\to G$, a closed subgroup $U$
normalized by $i(M)$, a compact subgroup $K$ and Haar measures satisfying
the Iwasawa formula. Both $i(M)$ and $U$ must be stable under $\theta$,
and $(m,u)\mapsto i(m)u$ must be a closed embedding.

Define $\tau$ by $i(\tau m)=\theta(i(m))$. Injectivity of $i$ gives the
multiplication law and $\tau^2=1$, and the embedding gives continuity.
Thus $i$ also serves as the map of twisted spaces. Their right actions
use the twists, so the product in the [chart](../SimultaneousTransfer/ParabolicIntegral.md)
is $(m,u)\mapsto i(m)\theta(u)$. It is a closed embedding by precomposition
with the homeomorphism $1_M\times\theta|_U$.

The twisted adjoint action on $U$ is

$$a_m(u)=i(m)\theta(u)i(m)^{-1}.$$

The Haar modulus of $\theta|_U$ is one by involutivity. The modulus of
conjugation by $i(m)$ is the positive normalizer character $\chi_U(i(m))$.
The proof identifies the Borel measurable structure used for that character
with the one induced from $G$. The character has open kernel, so its pullback
along $i$ and the positive square root $r(m)=\sqrt{\chi_U(i(m))}$ are locally
constant. The Haar scaling law gives

$$(a_m)_*du=r(m)^{-2}\,du.$$

With this root and the supplied Iwasawa measures, `ParabolicChart.constantTest`
for the trivial character gives the normalized linear map on Schwartz–Bruhat tests.
