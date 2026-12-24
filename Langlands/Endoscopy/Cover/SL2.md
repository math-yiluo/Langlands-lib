# Kaletha's cover of the quadratic torus in SL₂

`EndoscopicSL2.SL2Statement` specializes Kaletha, *Covers of reductive groups and functoriality*, Definitions 2.1.1 and 2.1.4, (2.2.2) and Construction 2.8.3, to the norm-one torus of $E=F(\sqrt d)$ in $\mathrm{SL}_2$. For the orbit construction and pinned map see also Kaletha, *On L-embeddings and double covers of tori over local fields*, Definition 3.1.1 and (4.1.1). The explicit coordinate formulas follow from the degree-two lattice and the adjoint matrix realization in [SL2EllipticTorus](../Data/SL2EllipticTorus.md).

Let $F$ be a proper nontrivially normed field of characteristic zero, $d$ a nonsquare, $K$ a separable closure, $\Gamma=\mathrm{Gal}(K/F)$ with the Krull topology and $\tau:E\hookrightarrow K$. Write $T=\ker(N_{E/F})$, $\Gamma_E$ for the stabilizer of $\tau$ and $\epsilon$ for the quadratic character of $\Gamma/\Gamma_E$.

## Kernel

In the cocharacter lattice of $T$ use the generator with coordinate one at $\tau$. Evaluation there, `scalarCocycle`, is an injective homomorphism whose image consists exactly of the locally constant functions $f:\Gamma^2\to\mathbb C^\times$ satisfying

$$
 f(1,s)=f(s,1)=1,\qquad
 f(s,r) f(sr,u)= f(r,u)^{\epsilon(s)} f(s,ru).
$$

The statement identifies $\widetilde\pi_1(T)$ by `torusKernelMap` with the Pontryagin dual of the discrete group so described. In particular both arguments range over the full absolute Galois group. The quadratic quotient governs the action on coefficients. No coboundaries are divided out.

## Pinned embedding

Use [the symmetric orbit computation](EndoscopicSL2.md). The coroot word has degree two for every pinning scale. The pinned representative $n(s)$ is $1$ on $\Gamma_E$ and `reflection b` on the other coset, for a choice of scale $b$ giving the matrix Weyl element. The Tits factor set is trivial. The statement identifies `TorusLGroup 1` homeomorphically and multiplicatively with the subgroup of the quadratic datum in [SL2QuadraticDatum](../Data/SL2QuadraticDatum.md). In the coordinates $(e,h,2f)$ the embedding sends

$$
 (z,s)\longmapsto (\operatorname{diag}(z,1,z^{-1})\,n(s),s),
$$

where $z$ denotes the same evaluation coordinate. This is the Galois form of the pinned embedding with trivial additional twist.

## Cover and characters

The pullback for the single symmetric orbit is identified over rational points with [rootCover](../EllipticSL2/RootCover.md). Its elements are pairs $(z,[a])$ with $z\in E^1$, $[a]\in E^\times/N_{E/F}E^\times$ and $a/\bar a=z^2$. For the sign identification we use `EllipticSL2.LocalClasses d`, supplied for nonarchimedean local fields and for the real field by `EllipticSL2.localStatement` in [LocalProof](../EllipticSL2/LocalProof.md).

The torus has the matrix topology and the quadratic algebra has the finite dimensional vector space topology. Give the cover the subspace topology in the product with the orbit quotient. The map `coverCoordinates` to $E^1\times\mu_2(\mathbb C)$ is a topological group isomorphism taking the section $z\mapsto(z,[z])$ to $(z,1)$. For the sign inclusion of [EndoscopicSL2DescentProof](EndoscopicSL2DescentProof.md) the continuous genuine characters are exactly

$$
 x\longmapsto\theta(\operatorname{pr}(x))\,\operatorname{liftSign}(x),
 \qquad \theta\in\operatorname{Hom}_{\mathrm{cts}}(E^1,\mathbb C^\times),
$$

with $\theta$ unique. This gives the continuous version of the algebraic character formula in [Genuine](../EllipticSL2/Genuine.md) using `Cover.GenuineCharacter`.
