# Constructing the homomorphism of extensions at a place

T. Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
Corollary 3.3.8 on p. 32 and §3.6, diagram (3.20) on pp. 43–44, uses the
agreement of two local degree-two classes to obtain a map of extensions.
`LocalComparison.localizingMap` implements the construction given continuous
sections and a continuous cochain witnessing this agreement. The arithmetic
comparison for the distinguished classes is an input to this construction.

## Comparison data

Write $D$ for the decomposition homomorphism and $g$ for
[`geometricLocalization`](GeometricLocalization.md), so we view the target band
on global geometric points. Let $s$ and $t$ be continuous sections of the
local and global extensions $W$ and $E$. Denote their factor sets by $c,d$,
respectively, with $s(\sigma)s(\tau)=i_W(c(\sigma,\tau))s(\sigma\tau)$ and
similarly for $t$. Here $i_W,i_E$ denote the two kernel inclusions. The global
factor set is a [normalized cocycle](Gerbe.md). `LocalComparison` supplies a
continuous cochain $b$ on the local Galois group with values in the global band
satisfying

$$
g(c(\sigma,\tau)) b(\sigma\tau)
 = b(\sigma)\,{}^{D\sigma}b(\tau)\,d(D\sigma,D\tau).
$$

## Construction

The adjusted lift $l(\sigma)=i_E(b(\sigma))t(D\sigma)$ projects to $D\sigma$.
By conjugation in $E$ and the cochain identity it satisfies
$l(\sigma)l(\tau)=i_E(g(c(\sigma,\tau)))l(\sigma\tau)$ (`lift_mul`).
For $w\in W$ over $\sigma$, define the coordinate $q(w)$ by
$i_W(q(w))=ws(\sigma)^{-1}$. This lies in the kernel by the section identity.
The local band is a closed subspace of a product of finite discrete groups,
so it is compact. Its continuous injection into the Hausdorff group $W$ is
therefore an embedding, which gives continuity of $q$.

For $w'$ over $\tau$, the factor set relation and conjugation in $W$ give
$q(ww')=q(w)\,{}^{\sigma}q(w')\,c(\sigma,\tau)$ (`coord_mul`). Equivariance
of $g$ and `lift_mul` now give multiplicativity of the continuous map

$$
w\longmapsto i_E(g(q(w))) l(\sigma).
$$

It preserves the identity by cancellation. Since $q(i_W(x))=x q(1)$, the map
restricts to $i_E\circ g$ on the band even for an unnormalized local section.
The projection formula for $l$ yields the other square of the
[localizing map](Localization.md).
