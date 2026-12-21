# The pseudo-fundamental group

The source is T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, §2.1, Definition 2.1.1 and Fact 2.1.2, p. 10
(`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`).
The proof of Lemma 2.2.8(1) on p. 16 specifies the discrete topology for
Galois cochains. The proof of Proposition 2.9.1 on p. 42 uses the
normalization at the identity when it identifies two-cocycles of a group
of order two with invariant elements by evaluation at the pair of generators.

## Construction

Fix a separable closure $K/F$. Use the Krull topology on
$\Gamma=\operatorname{Gal}(K/F)$. For a connected reductive group scheme
$G/F$, `GroupScheme.AlgebraicFundamentalGroup.fundamentalGroupGalois`
provides the integral module $M=\pi_1(G)$ with its Galois action $\rho$.
The quotient is taken on geometric cocharacters of a maximal torus by
the image from its preimage in the simply connected derived cover.
In particular the quotient retains its torsion.

`DualPoints M` is $\operatorname{Hom}_{\mathbb Z}(M,\mathbb C^\times)$,
written using `Multiplicative M`. The action `dualAct` sends $a$ to
$m\mapsto a(\rho(s^{-1})m)$. For any integral representation,
`cocycleSubgroup` takes locally constant maps $t$ on $\Gamma^2$ into this
group with $t(1,s)=t(s,1)=1$ and
$$
t(s,r)(m)t(sr,q)(m)=t(r,q)(\rho(s^{-1})m)t(s,rq)(m).
$$
Local constancy is imposed on the full character-valued map.
`TwoCocycle` equips this subgroup with the discrete topology.
`TwoCocycle.rep` and `TwoCocycle.eval` expose the subgroup and its values.
`PseudoFundamental F K G hG` is the Pontryagin dual of that entire group
of cocycles, with the compact-open topology on continuous homomorphisms to
the unit circle. There is no quotient by coboundaries.

`cocyclePull` precomposes each coefficient character by an equivariant
linear map. The two contravariant operations of coefficient pullback and
Pontryagin duality give `pseudoFundamentalMap`. It uses the geometric
`fundamentalGroupMap` and the equivariance proved by
`algebraicFundamentalGroupMap` in `Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof`.

## Assertion

`PseudoFundamentalStatement` asks for compactness, the Hausdorff and
topological group properties, identity and composition of the continuous
maps, and surjectivity whenever the algebraic fundamental group map is
surjective. Commutativity is built into the Pontryagin dual. As these
claims use only the Galois modules and maps, the formulation extends the
local field setting to arbitrary fields and covers every connected
reductive group as in Fact 2.1.2. This page concerns the kernel in (2.1.1)
and does not construct the middle term of that extension.
