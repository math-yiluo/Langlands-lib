# The cover on rational points of a twisted Levi

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), p. 1283, Definition 6.4.1(1) and Lemma 6.4.2
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

For a twisted Levi $M\subset G$ over $F$, take $T=M_{\rm ab}=M/M_{\rm der}$,
$q:M\to T$ the quotient and $D$ the datum of Definition 6.1.2, whose indices
are Weyl orbits of complementary roots. The algebraic construction makes sense
for every group scheme map $q$ to a commutative group scheme equipped with
`CoverDatum` over $F$ and $K$. In this generality it does not assert that $q$
is an abelianization or that $D$ arises from roots.

`leviQuotient` is the induced homomorphism on $F$-points. The subgroup
`CoverDatum.LeviCover D q` is

$$ \{(z,m)\in T(F)_\pm\times M(F)\mid p_D(z)=q(m)\}, $$

where $T(F)_\pm$ denotes `D.DoubleCover` and $p_D$ its projection. This order
of factors agrees with `GroupTheory.Pullback`. With topologies on the fields,
the subgroup inherits the subspace topology from the quotient topology on the
torus cover and the regular-function topology on `ReductivePoints F M`.
`leviToTorus` and `leviProjection` are first and second projection.
`leviInl` sends $a\in\mu_2(\mathbb C)$ to $(i_D(a),1)$, and `leviKerLift`
sends $m\in\ker q(F)$ to $(1,m)$. The latter map comes directly from the
pullback and uses no choice of lifts of rational points of $T$.

Let $j:S\to M$ be the inclusion of a maximal torus and use `leviInclusion`
on points. For Lemma 6.4.2 one uses $C$ attached to
$R(S,G)\setminus R(S,M)$. Given a homomorphism $g:C.\mathrm{DoubleCover}\to
D.\mathrm{DoubleCover}$ satisfying $p_Dg=qjp_C$, `leviLift` sends
$x\mapsto(g(x),j(p_C(x)))$. The square alone suffices to form this map.
For the intended $g$ from Fact 6.1.7(1) and Proposition 5.5.1, continuity
and the identity on $\mu_2$ are the other requirements of Definition 5.1.1.
This file defines the maps. It supplies neither those hypotheses nor the
construction on the dual side using the full roots in Lemma 6.4.3.
