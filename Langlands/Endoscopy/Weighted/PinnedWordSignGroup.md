# Word images of pinned root vectors in a Chevalley model

This module proves `PinnedWordSignStatement` (stated in
`Langlands.Endoscopy.Weighted.PinnedWordSign`) as the theorem
`Langlands.Endoscopy.Weighted.PinnedWordSign.pinnedWordSign`. It identifies the
adjoint action of words of pinned simple lifts with conjugation by the integral
word matrices of a Chevalley model. It then applies the integral sign
comparison `exists_sign` of `Langlands.Endoscopy.Weighted.PinnedWordSignMatrix`.

## Setting

Let `p` be a split pinning of an affine group scheme `H` over a field `E`, and
let `m : KostantRootMaps p (fun _ => 1)` be root maps with unit coefficients.
For integral `SL₂`-data `S` of the simple roots, `S.toChevalleyLieData.toChevalleyData`
is a Chevalley datum. `Mc` is a Chevalley model of it over `E`, and
`p.chevalleyIso Mc` is the isomorphism of `H` with the model group that
respects the pinnings. The faithful representation of the model sends a point
`g` of `H` to the matrix `modelMatrix Mc g` (from
`Langlands.Endoscopy.Weighted.FacetWordIntegrality`). It sends a Lie algebra
vector to `Mc.lieMat`.

## The negative root maps

`neg_eq_chevalley_one` shows, for a field with an element $y\neq0$,
$1+y\neq0$, that the negative map $x_{-a}$ of `m` is the root map of the
Chevalley model at $-\alpha_a$. The positive map agrees with the model's root
map by `KostantRootMaps.pos_eq_chevalley`. The negative map is a scalar
multiple $l\cdot$ of the model's negative root map, since both represent the
same root subgroup with the same torus weight
(`exists_eq_scaleHom_comp_of_factor`). The rank-one relation of `m`,
evaluated with $y$, shows $l\neq0$ (`ne_zero_of_relationOver`). In the model,
$x_{-a}(-1)x_a(1)x_{-a}(-1)$ is a torus point times a Weyl point, so it
normalizes the torus (`rootPt_opp_mul_rootPt_mul_rootPt_opp`). Hence $x_a(1)$
with $x_{-a}(-1)$ on both sides is an opposite factor pair
(`RelativeRoot.IsOppositeFactorPair`). This pair transports to `H` through
`p.chevalleyIso Mc`. Then
`LocalSplitCell.one_add_mul_eq_zero_of_isOppositeFactorPair` gives
$1+1\cdot(-1)/l=0$, that is $l=1$.

## Matrices of words

* `modelMatrix_simpleLift_eq`: the matrix of the simple lift
  $n_a=x_a(1)x_{-a}(-1)x_a(1)$ is the image of the integral Weyl matrix
  `S.weylMat a`. This is computed from `modelMatrix_simpleRootPoint` and the
  identification of the model's root operators with those of `S`
  (`SimpleRootData.rootOp_simple`, `SimpleRootData.rootOp_reflectionPerm_self`).
* `modelMatrix_word` and `modelMatrix_word_inv`: a word $n_w$ has matrix
  `S.wordMat w`, and its inverse has matrix `S.wordMatInv w`. The first is
  proved by induction on `w`, and the second follows from
  `S.wordMat_mul_wordMatInv`.
* `lieMat_word_rootVector`: the image of the pinned root vector $e_i$ under
  $\operatorname{Ad}(n_w)$ has matrix $n_wE_in_w^{-1}$. This combines
  `targetMapLinear_adjoint`, `ChevalleyData.ChevGroup.lieMat_adjoint` and
  `lieMat_rootVector`.
* `lieMat_targetMapLinear_injective`: the Lie algebra of `H` embeds into
  matrices through the model.
* `simpleWord_smul`: `simpleWord p w` acts on characters as `weylWord` of the
  based root datum.

## Proof of the statement

Given the two pinned groups, choose integral `SL₂`-data `S`, `S'`
(`nonempty_simpleRootData`) and Chevalley models over `K` and `K'`
(`nonempty_chevGroup`). By `simpleWord_smul` the hypothesis becomes
$s_w\alpha_i=s_{w'}\alpha_j$ in `weylWord` form. Then `exists_sign` gives one
$z=\pm1$ relating the integral matrices for `S` and for `S'`. Each of the two
required identities follows by applying the injective map
`lieMat_targetMapLinear_injective` and rewriting both sides with
`lieMat_word_rootVector`. `map_int_zsmul` moves the integer $z$ through the
base change of matrices.

## Mathematical origin

Steinberg, `steinberg-2016-lectures-chevalley-groups`, Chapter 3, Lemma 19(a)
and Lemma 20(b), gives these signs for Chevalley groups. Here the signs are
compared for two pinned groups over unrelated fields. Each group is identified
with a Chevalley model built from integral `SL₂`-data, and the integral
matrices are compared in `PinnedWordSignMatrix`.
