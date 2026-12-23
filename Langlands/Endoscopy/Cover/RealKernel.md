# The real kernel and its finite-order characters

`Langlands.Endoscopy.Cover.RealKernelStatement` isolates the inclusion and finite-character comparison of Kaletha, *On certain covers of reductive groups*, arXiv:2209.14357v2, §2.9, (2.9.1), Proposition 2.9.1 and Corollary 2.9.2, pp. 42–43, with the compact projection of Lemma A.4, p. 73.

Let $\Gamma=\{1,\sigma\}$ be discrete of order two and let $M$ be an additive abelian group with a $\Gamma$-action $\rho$. In the real application $M=\pi_1(G)$ has its algebraic action. With this convention the real discrete kernel of (2.9.1) is $M_\Gamma$. The negative sign from the analytic $2\pi i$ convention is already accounted for in (2.9.1). `RealKernel` uses multiplicative notation on these coinvariants.

Write $Z$ for the discrete group of normalized two-cocycles with coefficients in $\operatorname{Hom}(M,\mathbb C^\times)$. Evaluation at $(\sigma,\sigma)$ gives an isomorphism `realValue` from $Z$ onto $\operatorname{Hom}(M_\Gamma,\mathbb C^\times)$. The map `realEmbedding` from $M_\Gamma$ to the Pontryagin dual $Z^*$ is given by

$$
[m]\longmapsto\left(t\longmapsto
\frac{t(\sigma,\sigma)(m)}{|t(\sigma,\sigma)(m)|}\right).
$$

It is injective and natural under equivariant integral linear maps. Here naturality is stated on representatives, which generate the whole quotient. For every positive $n$, restriction along this map bijects continuous homomorphisms $Z^*\to\mu_n(\mathbb C)$ with homomorphisms $M_\Gamma\to\mu_n(\mathbb C)$. For a character represented by $t$, the restriction takes exactly the values of `realValue` at $t$.

These assertions make sense without finite generation. The identification of the component group with a profinite completion in Proposition 2.9.1 is separate from this statement.
