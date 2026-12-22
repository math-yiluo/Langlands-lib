# Dual torus embeddings for all maximal tori over the number field

Let $G$ be connected reductive over a number field $F$, $\bar F$ = `AlgebraicClosure F` and
$\Gamma=\operatorname{Gal}(\bar F/F)$. Fix a maximal torus in the form of a choice
$a_0$ (`AlgebraicFundamentalGroup.Choice`).

## The L-group

For a choice $a$, `pin hG a` is the Galois pinning datum
`LocalDuality.maximalPinning` with torus $T_a$: a pinning of $G_{\bar F}$ relative to
$T_{a,\bar F}$ together with its Galois action. `baseDatum hG a₀` is its based root datum
`LocalDuality.pinningDatum`, with cocharacter lattice $Y=X_*(T_{a_0,\bar F})$, and
`star hG a₀` is the star action $\Gamma\to\operatorname{Aut}(\text{based datum})$
(`LocalDuality.pinningStar`).

`exists_open_le_ker_star`: the star action is trivial on the open subgroup of finite index
fixing a finite extension (`starActionContinuity`). Hence its image `outer hG a₀` is finite.
`theLGroup hG a₀` is `lgroup` of `LGroup` for the induced representation over this finite
group, with $\Gamma$ acting through `outerProj`. Its dual group is $\rho(\widehat G)$
(`theLGroup_dual`).

## Transport between tori

For each choice $a$, `transport hG a₀ a` is a structure `Transport` chosen from
`StarActionIndependence.starActionIndependence`. It consists of a point $g_a\in G(\bar F)$
whose inner automorphism carries $T_{a_0,\bar F}$ to $T_{a,\bar F}$ through an isomorphism
$\varphi_a$, and an equivalence $e_a$ of root data with weight map induced by $\varphi_a$. The
equivalence maps the base of $a_0$ to the base of $a$ and intertwines the two star actions.
`dualTransport hG a₀ a` is the induced isomorphism
$$\operatorname{Hom}(X_*(T_{a,\bar F}),\mathbb C^\times)\to\operatorname{Hom}(Y,\mathbb C^\times),
\qquad z\mapsto z\circ(e_a^\vee)^{-1},$$
where $e_a^\vee:X_*(T_{a,\bar F})\to Y$ is the coweight map of $e_a$.

## The embeddings

`embed hG a₀ a` is $\rho\circ$ `dualSection` $\circ$ `dualTransport`. The clauses of
`Elliptic.IsDualEmbedding` hold:

- `embed_injective`, `embed_range_le`: injective, with image in the dual group.
- `embed_diagonal`: diagonal with weights $(e_a^\vee)^{-1}$ of `torusWeight`
  (`rep_dualSection_val`).
- `embed_centralizer`: the image is self-centralizing (`rep_range_inf_centralizer`).
- `embed_coroots`: $x\in X_*(T_{a,\bar F})$ is a dual root of the embedding iff
  $e_a^\vee(x)$ is a coroot of the base datum (`isDualRoot_embed_iff`, from
  `isDualRoot_iff`), iff $x$ is a coroot of the root datum of $a$, since $e_a$ is an
  equivalence of root data (`coweightEquiv_mem_range_coroot`). The root datum is the one
  stored in `pin hG a`, with `IsRootDatumOf` and reducedness.
- `embed_galois`: for $\sigma\in\Gamma$ the Galois action on the root datum of $a$ is
  $w_a\cdot\mathrm{star}_a(\sigma)$ with $w_a$ in the Weyl group
  (`GaloisPinningData.exists_weyl_mul_galoisAction_eq_starAction`). Transporting
  $w_a^{-1}$ by $e_a$ (`StarActionIndependence.conjAut`) gives a Weyl element $w'$ of the base
  datum. `exists_conj_iff_weyl` realizes $w'$ by some $\rho(h)$. The lift
  $\rho(h)\,S(\mathrm{star}(\sigma))$ lies over $\sigma$ in the L-group. Conjugation by
  $S(\mathrm{star}(\sigma))$ acts on $\rho(\widehat T)$ through the star action
  (`blockShift_conj`, `dualPointAction_section`). The lattice identity
  `galois_lattice_identity`, with the intertwining of star actions by $e_a$, shows that the
  lift acts on the embedding through $z\mapsto z\circ\sigma^{-1}$, which is
  `Elliptic.torusAction a σ⁻¹`.
