# Computation of the quadratic SL₂ cover

`EndoscopicSL2.sl2` proves [SL2Statement](SL2.md). The calculation combines the rank-one cocharacter lattice of a quadratic norm-one torus, the adjoint matrix representation and the topology of the orbit pullback. It uses the formulas of Kaletha, *Covers of reductive groups and functoriality*, Definitions 2.1.1 and 2.1.4, (2.2.2) and Construction 2.8.3 (pp. 10, 14, 41), and *On L-embeddings and double covers of tori over local fields*, Definition 3.1.1 and (4.1.1) (pp. 1237, 1252). We take $E=F(\sqrt d)$ and fix the embedding $\tau:E\hookrightarrow K$ of the statement. The pinned map below uses the trivial additional twist in Construction 2.8.3.

## Cocycles

By `dualEmbedding_action` the Galois action on the complex dual agrees with conjugation by `weylHom`. For the stabilizer of the chosen embedding this is the identity. On its other coset `weyl_conj_torus` gives inversion. Reading entry $(0,0)$ of the diagonal matrix proves the action formula on the evaluation coordinate.

Apply this coordinate, a multiplicative equivalence, to both sides of the character-valued cocycle equation. It preserves both normalizations, and composition with the coordinate or its inverse preserves local constancy. The resulting `scalar_iff` proves the range assertion by applying the inverse coordinate pointwise. Injectivity follows pointwise as well. The two arguments of each cocycle range over the full Galois group. Only the action on a scalar factors through the quadratic quotient, and we take no quotient by coboundaries. Now `torusCover` gives bijectivity of `torusKernelMap` without using the ordinary correspondence or any cochain lifting input. The continuous bijection from the compact dual to a Hausdorff group is closed, so it gives the claimed topological isomorphism.

## Matrices

With trivial two-cocycle the product in `TorusLGroup` reduces to that of the semidirect product. The coordinate identities are continuous in both directions since both topologies are induced from the same product. Compose this isomorphism with `normOneLHomeo` from [SL2TopologicalDual](../Data/SL2TopologicalDual.md). The pinned scale comes from `orbit` in [EndoscopicSL2Proof](EndoscopicSL2Proof.md). Substituting its reflection formula and the stabilizer criterion gives the matrix

$$\operatorname{diag}(z,1,z^{-1})\,n(s),$$

where $z$ is the evaluation coordinate and $n(s)$ is $1$ on the stabilizer of $\tau$ and `reflection b` on the other coset. The Galois coordinate remains $s$. `EndoscopicSL2Proof` also supplies `corootWord_eq` and the orbit pullback identification `orbitEquiv`.

## Continuous characters

For the topological splitting and the character comparison we assume `EllipticSL2.LocalClasses d`, which includes the identification of the quadratic norm classes with the signs. A point of `rootCover d` is a pair $(z,[a])$ with $a/\bar a=z^2$. Since $z$ has norm one, $z/\bar z=z^2$, so $z\mapsto(z,[z])$ gives the section used here.

In the matrix topology `rootProjection_continuous`, `liftSign_continuous` and `rootSection_continuous` from [CoverTopology](../EllipticSL2/CoverTopology.md) apply directly. For the inverse to `coverCoordinates`, multiply the section by the included sign as in `coordinates_inv`. This is continuous since the sign group is discrete. The character $x\mapsto\theta(\operatorname{pr}(x))\operatorname{liftSign}(x)$ is continuous and on the included sign $a$ takes the value $\theta(1)a=a$. Restriction along the continuous section recovers the original character. Conversely the decomposition into a section value and an included sign recovers any genuine character from this restriction.
