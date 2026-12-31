# Finite parabolic chart reduction

`Generation.finiteCharts` proves `Generation.FiniteCharts` from
`InductionGenerationInputs`. Fix a characteristic-zero nonarchimedean local
field and a source space $X$ with admissible character. The finite list is
chosen before any inducing series. The proof first bounds the possible
Levi and radical images, then the twisted origins for each such choice.

## A finite set of subgroup data

Choose a maximal split torus $i:T\to G$ by `exists_maximalSplitTorus`.
The module `FiniteChartGeometry` moves any chart to one whose Levi contains
$i$. For such a chart, consider the subgroup functors represented by its
parabolic, Levi and radical in $G$. The torus factorization implies containment
in the Levi on every test scheme. `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi`
presents the first two images as the parabolic and centralizer of a single
cocharacter. The radical image is its dynamic unipotent subgroup by
`Dynamic.range_comp_radical_eq_unipotent_of_reductive`. The structural theorem
for this triple makes it a `SemistandardSpectralIndex i`.

By `semistandardSpectralFiniteness` this index type is finite. For each
index $p$, `fiber p` consists of the positioned charts matching its Levi and
radical functors. These sets cover the positioned charts. The covering
argument requires no disjointness hypothesis. Matching the Levi and radical
functors suffices for the chart move.

## A finite choice of origins

Fix a chart $E$ in a nonempty fiber. For another chart $C$ there, the two
Levi schemes represent the same subgroup functor. This gives an isomorphism
$e:M_C\to M_E$ commuting with the inclusions. Write $z_C,z_E$ for the
origins and $i_E$ for the Levi inclusion. The automorphism
$$
\alpha_E\circ e\circ\alpha_C^{-1}\circ e^{-1}
$$
of $M_E$ induces conjugation by $w_C=z_E z_C^{-1}$ in $G$. Indeed, the two
twist squares identify its ambient action with the composite of the inverse
of $\operatorname{Int}(z_C)\circ\alpha$ followed by
$\operatorname{Int}(z_E)\circ\alpha$. This proves the normalizer condition
as an identity of scheme morphisms.

Use the dynamic presentation from `E.Q.L.exists_invariantCocharacter` and
`IsRationalLeviSubgroup.exists_finite_normalizer_representatives_of_dynamicParabolic`.
There are finitely many points $t_j$ such that every $w_C$ has the form
$t_j i_E(c)$ with $c\in M_E(F)$. For each $j$ with a nonempty class choose
one chart $D$ in it. If $w_D=t_j i_E(d)$ and $w_C=t_j i_E(c)$, then
$$
z_D z_C^{-1}=w_D^{-1}w_C=i_E(d^{-1}c).
$$
Equality of Levi functors on the base scheme yields $b\in M_C(F)$ with
$z_D=i_C(b)z_C$. The identification of $M_D$ with $M_C$, the ambient
identity element and $b$ define a `ChartMove C D`. Indeed, equality of
radical functors gives equality on rational points, and the two twist squares
give the twist relation after composing with the monic Levi inclusion.

## Uniform transfer of series

`covered_union` combines the finite choices first over origin classes and
then over the semistandard indices. Empty sets require no representatives.
Enumerate the resulting finite set by `Fintype.equivFin`.
For any input chart, compose its positioning move with the move to a chosen
representative. `ChartMove.dimension` gives equality of Levi Lie dimensions.
For every series on the input chart, `ChartMove.transport` from
`FiniteChartTransport` gives a series on that representative and the
`Pullback` identity simultaneously at every parameter.
