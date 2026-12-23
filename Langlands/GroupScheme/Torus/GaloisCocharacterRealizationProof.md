# Realizing an equivariant cocharacter map over a separable closure

`Langlands.GroupScheme.torusGaloisCocharacterRealization` proves
`TorusGaloisCocharacterRealizationStatement`. Let $K$ be a separable closure of $F$,
let $M$ be a finite free integral lattice with an action $\rho$ of
$\Gamma=\operatorname{Gal}(K/F)$ having open kernel, and let
$y:M\to X_*(T_K)$ be equivariant for an $F$-torus $T$. The proof constructs
an $F$-torus $S$, a morphism $f:S\to T$ over $F$ and a $\Gamma$-equivariant
isomorphism $e:M\to X_*(S_K)$ with $f_K\circ e(m)=y(m)$ for every $m$.
The map $y$ may have a kernel.

## The torus

`GaloisCocharacterRealization.factor` uses the Krull neighborhood basis at
the identity to choose a finite normal subextension $L/F$ of $K/F$ with
$\operatorname{Gal}(K/L)\subseteq\ker\rho$. Separability makes $L/F$ Galois.
Restriction onto $\operatorname{Gal}(L/F)$ is surjective and its kernel is
precisely this fixing subgroup. Hence $\rho$ factors through restriction,
giving an action $\tau$ on the same $M$.

`GaloisCocharacterRealization.finiteLevel` applies
`torusGaloisLatticeRealization` to the contragredient action on $M^\vee$.
This gives $S$ split over $L$ and an equivariant isomorphism
$d:M^\vee\to X^*(S_L)$. Biduality for $M$ and the perfect lattice pairing
for $S_L$ give the isomorphism $e_L:M\to X_*(S_L)$ characterized by
$$
\langle d(x),e_L(m)\rangle=x(m).
$$
To compare $\sigma e_L(m)$ with $e_L(\tau(\sigma)m)$, pair the former
with $d(x)$. Moving $\sigma$ to the character gives
$\sigma^{-1}d(x)=d(x\circ\tau(\sigma))$. Thus both pairings equal
$x(\tau(\sigma)m)$, which proves equivariance since $d$ is surjective.

## Extension and descent

Compose $e_L$ with `cocharacterLattice.towerExtension` from $L$ to $K$.
It is bijective because $S_L$ is split, and `cocharacterLattice.towerExtension_galois`
intertwines each $\sigma\in\Gamma$ with its restriction to $L$. The resulting
$e$ therefore intertwines $\rho$ with the given action on $X_*(S_K)$.

Finally $y\circ e^{-1}$ is an equivariant integral linear map on the geometric
cocharacter lattices of $S$ and $T$. The theorem
`Langlands.Endoscopy.Rigid.exists_hom_of_latticeMap` in `RegularTorus`
realizes it by a morphism over $F$ using split torus homomorphisms and Galois
descent. Applying the resulting equality of linear maps at $e(m)$ gives
the required equality of cocharacters. This last step works over $K$,
so the field $L$ chosen from $\rho$ need only split $S$.
