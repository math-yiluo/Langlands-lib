# Crossed homomorphisms into coinduced modules

Module `Langlands.Endoscopy.Rigid.Global.CoinducedCocycle`.

This module proves an explicit form of the vanishing of $H^1$ for a module coinduced from a
subgroup of finite index on which the crossed homomorphism is trivial. It is an internal,
standard lemma (Shapiro's lemma for the trivial subgroup, with an explicit witness), used in
[GlobalVanishingLevel](GlobalVanishingLevel.md) for the dual of the free coordinates of
[GlobalFreeCharacters](GlobalFreeCharacters.md).

## Statement

`exists_coboundary_of_coinduced U hU z hz hzU π hπ`. Let $G$ be a group acting on a
commutative group $X$ by automorphisms (`MulDistribMulAction`), and let $U \le G$ be a subgroup
with finite quotient $G/U$ that acts trivially on $X$. Let $z : G \to X$ satisfy
$z(\sigma\tau) = z(\sigma)\cdot\sigma z(\tau)$ and $z(u) = 1$ for $u \in U$. Suppose that
$\pi : X \to X$ is a homomorphism such that
$$\prod_{\theta \in G/U} r_\theta \cdot \pi(r_\theta^{-1} \cdot x) = x \quad (x \in X),$$
where $r_\theta$ is the representative `θ.out` of the coset $\theta$. Then
$z(\sigma) = q^{-1}\cdot \sigma q$ for one $q \in X$ and all $\sigma \in G$.

The condition on $\pi$ says that $X$ is the product of the translates of the image of $\pi$,
which is how coinduction from $U$ is used in [GlobalVanishingDual](GlobalVanishingDual.md)
(`prod_dualAtOne`).

## Proof

Put $q = \prod_\theta r_\theta \cdot \pi(z(r_\theta^{-1}))$.

- For $g \in G$, the elements $g r_\theta$ and $r_{g\theta}$ differ by right multiplication by
  an element of $U$ (`out_inv_mul_mem`), so they act in the same way on $X$.
- From the cocycle identity, $z(1) = 1$ and $z(uw) = z(w)$ for $u \in U$. Hence
  $z(r_{\sigma^{-1}\theta}^{-1}) = z(r_\theta^{-1}\sigma)$.
- Therefore $\sigma q = \prod_\theta r_{\sigma\theta}\cdot\pi(z(r_\theta^{-1}))$. Reindexing by
  $\theta \mapsto \sigma^{-1}\theta$ gives $\prod_\theta r_\theta\cdot\pi(z(r_\theta^{-1}\sigma))$.
- The cocycle identity gives $z(r_\theta^{-1}\sigma) = z(r_\theta^{-1})\cdot r_\theta^{-1} z(\sigma)$.
  Since $\pi$ is multiplicative, $\sigma q = q \cdot \prod_\theta r_\theta \cdot \pi(r_\theta^{-1} z(\sigma))$.
  By the hypothesis on $\pi$ this equals $q \cdot z(\sigma)$, so $z(\sigma) = q^{-1}\cdot\sigma q$.
