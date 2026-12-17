# Projection to geometric components on continuous first cohomology

`Langlands.Ngo.Counting.componentH1` proves
[`ComponentH1Statement`](ComponentH1.md). Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §8.1.4 (p. 137), gives the comparison for a group
of finite type. The proof here uses the description by torsion in
§8.1.11 and the comparison of coinvariants in the proof of Lemma 8.1.12
(p. 139). These steps work for a commutative group scheme $G$ locally
of finite type over a finite field $k$, even when the group of components
is not finitely generated.

## Coefficients and coinvariants

Write $P=G(\bar k)$, $B=P/G^0(\bar k)$ and $c:P\to B$ for the projection.
By [`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md),
$c$ is surjective and the absolute Galois group acts by automorphisms on
$B$ compatibly with $c$. Writing $c$ additively and using `uliftIntLinearMap`
gives the morphism $f$ of integral representations. By
[`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md),
$P$ is smooth as a discrete Galois module. Surjectivity of $f$ then gives
smoothness of $B$ by `IsSmoothRep.of_surjective`.

Let $s$ and $t$ be the actions of geometric Frobenius $\sigma$ on $P$ and
$B$. Write $\delta_s(p)=p\,s(p)^{-1}$ and define $\delta_t$ similarly.
In `projectCoinvariants`, equivariance gives $c\delta_s=\delta_t c$,
so surjectivity gives $c(\operatorname{im}\delta_s)=\operatorname{im}\delta_t$.
The Lang assertion of `neutralPoint` gives
$\ker c\subseteq\operatorname{im}\delta_s$. Consequently
`Subgroup.comap_map_eq_self` computes the kernel of $P\to B_t$ as
$$
 c^{-1}(\operatorname{im}\delta_t)
 = c^{-1}(c(\operatorname{im}\delta_s))
 = \operatorname{im}\delta_s.
$$
The map onto $B_t$ thus induces an isomorphism $a:P_s\to B_t$ by
`QuotientGroup.liftEquiv`, with $a([p])=[c(p)]$. Restricting $a$ using
`MulEquiv.map_torsion` gives an isomorphism $a_T$ of the torsion subgroups.

## Evaluation of the coefficient map

Write $H$ for `coeffMap f 1` in multiplicative notation. For a continuous
one-cocycle $z$, `cohomologyπ_coeffMap_apply` expresses $H([z])$ as the
class of the induced cocycle. The lemma `cocycleFun_coeff` uses naturality
of the inclusion of cycles into cochains to identify its value at each
$g$ with $c(z(g))$.

Apply [`twistEvaluation`](../../GaloisCohomology/FiniteField/TwistEvaluationProof.md)
to both modules. Its isomorphisms $e_P$ and $e_B$ from continuous first
cohomology to torsion in the respective coinvariants satisfy
$$
 e_B(H([z]))=[c(z(\sigma))]=a_T(e_P([z])).
$$
The first equality gives the required formula. Every cohomology class has
a representative by `cohomologyπ_surjective`, so $e_B\circ H=a_T\circ e_P$.
The three isomorphisms in this identity imply that $H$ is bijective.
`ConcreteCategory.isIso_iff_bijective` now proves that `coeffMap f 1` is
an isomorphism of modules.
