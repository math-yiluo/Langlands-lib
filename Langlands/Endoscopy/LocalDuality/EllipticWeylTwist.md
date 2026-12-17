# Elliptic Weyl twists of Galois actions on root data

`EllipticWeylTwistStatement` is a purely combinatorial assertion about a root
datum with a Galois action. Let $F$ be a nonarchimedean local field with
separable closure $K$ and $\Gamma=\operatorname{Gal}(K/F)$. Let $P$ be a reduced
Mathlib `RootDatum ι M N`, with $\iota$ finite, whose roots have no common
nonzero zero on the coweight lattice $N$. Since $N$ then embeds in
$\mathbb Z^\iota$, both lattices have finite rank and the coroots span
$N\otimes\mathbb Q$. Let $\rho:\Gamma\to\operatorname{Aut}(P)$ be a group
homomorphism with open kernel. The statement asserts a locally constant
$w:\Gamma\to W(P)$ into the Weyl group such that

- $\sigma\mapsto w(\sigma)\rho(\sigma)$ is again multiplicative, that is, $w$
  is a cocycle for the action of $\Gamma$ on $W(P)$ by conjugation through
  $\rho$; and
- no nonzero $\nu\in N$ is fixed by the coweight maps of all
  $w(\sigma)\rho(\sigma)$.

The coweight map of an automorphism is `RootPairing.Equiv.coweightEquiv`; it
reverses products, which does not affect the fixed-point condition.

## Mathematical background

This is the lattice form of the existence of an elliptic maximal torus in a
quasi-split group over a local field; it is the twisting step indicated in the
paired page of `LocalEllipticTorusStatement`, following Kottwitz, *Stable trace
formula: elliptic singular terms*, Math. Ann. 275 (1986), proof of Theorem 1.2.
One standard route: write $\rho=u\theta$ with $\theta$ the action preserving a
base of $P$ and $u$ a Weyl cocycle; the twists $w\rho$ are then exactly the
twists $w'\theta$. Take $w'$ trivial on inertia $I$ and valued in the
$\theta(I)$-invariants of $W(P)$, which act on $(N\otimes\mathbb Q)^{\theta(I)}$
as the Weyl group of a root system spanning that space (the folding of root
systems by base-preserving automorphisms, going back to Steinberg,
*Endomorphisms of linear algebraic groups*, Mem. AMS 80 (1968)). Choosing
$w'(\mathrm{Frob})$ so that $w'(\mathrm{Frob})\theta(\mathrm{Frob})$ is a
twisted Coxeter element there, which has no nonzero fixed vector (Springer,
*Regular elements of finite reflection groups*, Invent. Math. 25 (1974)),
gives the required cocycle.

This file states the assertion and does not prove it.
