# Dual models with prescribed block coordinates and pinned torus

`Langlands.Stabilization.Descent.ParticularDual.models` proves
`ModelsStatement` from `ParticularModels`. Fix the given realization
`B : Blocks d θ` for the selected component of the global K-group. Write
$D$ for `pinningDatum d`, $\rho$ for `rep D B.φ`, $S$ for `blockShift D`,
and $q,p$ for `B.q, B.p`. The Galois L-group $L$ and the twist $S(p)$
are the two entries of `B.coordinates` throughout. The proof combines the
induced representation in `Elliptic.DualModelConstruction` with transport
of tori in `Endoscopy.Global.DualExtension`.

## The Weil pullbacks

By `mem_lgroupCarrier`, the fibre of $L$ over $\sigma$ consists of matrices
$g$ with $g S(q(\sigma))^{-1}\in\operatorname{im}\rho$. Since $p$ commutes
with $q(\sigma)$, the same test on $S(p)gS(p)^{-1}$ amounts to conjugating
$g S(q(\sigma))^{-1}$ by $S(p)$. This preserves the image by
`blockShift_conj`. Apply the calculation also to $p^{-1}$. The two
inclusions define a `TwistedMatrixLGroup`, so its `weilPullback` gives both
inclusions for every projection in `Coordinates.Normalizes`. The constant
function one is continuous, takes values in the dual centre, and satisfies
the cocycle equation since conjugation fixes one.

## The pinned torus

`Rigid.galoisPinning_isMaximalTorus` gives maximality over the number field.
Take the choice $a$ formed from this torus and the selected component's
derived cover. Its dual torus embeds by
$j=\rho\circ\mathtt{dualSection}$. By `lgroup_dual` the dual subgroup of
$L$ is $\operatorname{im}\rho$. Both factors of $j$ are injective,
`rep_dualSection_val` gives its diagonal weights, and
`rep_range_inf_centralizer` identifies its centralizer in the dual subgroup
with its image. Now `isDualRoot_iff` identifies the nonzero weights of
injective polynomial additive root subgroups with the coroots of $D$.
Thus `pinnedRoots` gives exactly the coroot range of the specified $d$.

For each $\sigma$, let $A$ denote the ordinary Galois action on the root
datum. The star action is $wA$ for a Weyl element $w$, and `B.star`
identifies it with the action of $q(\sigma)$. By `exists_conj_iff_weyl`,
some $x\in\operatorname{im}\rho$ realizes the coweight map of $w^{-1}$
on dual torus characters. The lift $x S(q(\sigma))$ lies over $\sigma$.
Conjugation by the shift acts via the star action by `blockShift_conj` and
`dualPointAction_section`. Coweight maps reverse products, so the composite
on characters is precomposition by the coweight map of $w^{-1}(wA)=A$.
This is the action `torusAction a σ⁻¹` required in `IsDualEmbedding`.

For self-comparison let $u$ be a geometric automorphism of the torus.
Inverting the conjugator exchanges $u$ and $u^{-1}$. Apply
`exists_normalizing_iff` to $u^{-1}$ and transpose its character condition
with `weightMap_iff_coweightMap`. The result asks for a Weyl element with
coweight map $\nu\mapsto u\circ\nu$. By `exists_conj_iff_weyl` this is
exactly the criterion for pullback along $u$ to be realized on $j$ by
conjugation in the dual subgroup.

## Extending the model

By `starActionContinuity` an open fixing subgroup acts trivially on the
based datum. `B.kernel` puts it in $\ker q$. Hence `lgroup_closed` and
`lgroup_section` give closedness and a continuous homomorphic section.
`lgroup_algebraic` and `lgroup_reductive` supply the other group conditions.

For each choice $b$, `extendAt` chooses a geometric matching
$t_b:T_a\to T_b$ through the identity of the ambient group. It sets
$t_a=1$ using the identity conjugator. The embedding at $b$ sends a
character $z$ to $j(z\circ(t_b)_*)$. At $a$ this equals $j$ pointwise,
which retains the prescribed embedding and its precise root comparison.
`datum_of_matching` transports the root datum. A Galois translate $t'$ of
$t_b$ is another matching, so $t_b^{-1}t'$ is induced by a normalizer.
Self-comparison then supplies the correction for `embedding_pull`. For an
isomorphism $u:T_b\to T_c$, `comparison_iff` and `compare_pull` reduce the
geometric and matrix comparisons to self-comparison for $t_c^{-1}u t_b$.
This proves coherence for every pair of choices.

Finally `starModels` takes a frame in the enlarged family of the given
quasi-split twist. `model_of_frame` carries the selected model from
`some i` to the adjoined component `none`, keeping $L$. At each place $v$,
`star_index` identifies the image of `none` under `enlargedMap v` with the
local quasi-split component. Applying `local_model` to that component
localization and `(H.localization v).closure` gives the model for the
specified restriction of $L$.
