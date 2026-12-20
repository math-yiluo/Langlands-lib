# The two fixed characters of the nonsplit torus of SL₂

`Langlands.Stabilization.Elliptic.SL2.DualStatement` gives the dual
calculation for the regular elliptic centralizer in simply connected rank
one. It uses only the following data about the embedding in the ambient
group. The maximal torus $T$ in an `AlgebraicFundamentalGroup.Choice` is
isomorphic over the number field $F$ to
$T_E=\ker(N:\operatorname{Res}_{E/F}\mathbb G_m\to\mathbb G_m)$ for
$E=F[\eta]/(\eta^2-d)$ with $d$ nonsquare, and the actual morphism
$T_1\to T$ from its preimage in the simply connected cover of the derived
group is an isomorphism. For $\mathrm{SL}_2$ the latter condition corresponds
to using the group itself as derived group and cover. The statement does
not construct the embedding.

## Galois action and evaluation

For every embedding $i:E\hookrightarrow\overline F$ there is an additive
coordinate $w:X_*(T_1)\simeq\mathbb Z$. The action in this coordinate
is $+1$ for $\sigma i=i$ and $-1$ otherwise. Some $\sigma$ moves $i$.
This is the integral action of Labesse–Langlands §2, p. 729, case (b).
Geometrically, the cocharacters of the kernel are the pairs of integers
with sum zero indexed by the two embeddings, by
[`normOneSeparableEmbeddingCocharacterEquiv`](../../../GroupScheme/Torus/WeilRestrictionNormOneCocharacters.md).
Swapping the two coordinates negates either one. There is no nonzero
invariant integral linear form, giving `IsEllipticTorus`.

The cokernel of the cocharacter map $X_*(T_1)\to X_*(T)$ vanishes, so
the fixed dual centre is trivial. Pullback to $T_1$ identifies the fixed
dual tori. Every fixed point lifts globally and therefore locally at every
place. In the [Kottwitz group](../KottwitzGroup.md) of §4.6 expressed on
$T_1$ as in §6.5, the subgroup is the whole fixed group and
`torusToKottwitz` is bijective.

The statement gives both the cardinality two and a multiplicative
isomorphism $\varepsilon:\mathfrak K(T/F)\simeq\mathbb Z^\times$ satisfying
$$
\kappa(x)=\varepsilon(\kappa)^{w(x)}
\qquad(x\in X_*(T_1)).
$$
Indeed, evaluation at a generator must be its own inverse, and either
sign gives a fixed character. The nonidentity point has kernel exactly
the even lattice, independently of the choice of generator. This explains
the sign on the primitive coroot in the simply connected case. The
calculation concerns the fixed dual points, without identifying the
global rational conjugacy classes with a two-element set.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, p. 729, case (b), for the sign action and parity.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §4.6, p. 379, and §6.5, p. 382, for the local lifting condition
  and its realization on the dual of the preimage torus.
