# Reduction of the archimedean generic segment image

This file proves `GenericSegmentImageReductionStatement`. For `F = ℝ` and `F = ℂ`, five
inputs together imply `GenericSegmentImageStatement`:

- holomorphy of normalized operators for tempered blocks (`TemperedHolomorphyStatement`);
- the discrete series segment diagram (`DiscreteSeriesSegmentDiagramStatement`);
- irreducibility of products of segment quotients (`SegmentHeadProductIrreducibleStatement`);
- existence of segment quotients (`SegmentQuotientExistenceStatement`);
- pointwise compatibility of normalized operators with induction in stages
  (`RefinedIntertwiningAtPointStatement`).

The route is the one in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS 22 (1989), §I.11, pp. 640–642, before the Proposition.

## Maps of `(𝔤, K)`-modules

The kernel of a map of `(𝔤, K)`-modules is a `(𝔤, K)`-submodule
(`Langlands.Archimedean.isGKSubmodule_ker_of_intertwine`). So a nonzero map out of an irreducible module is injective
(`injective_of_isIrreducibleGKModule`). If the image of `A` is isomorphic to an
irreducible module, then the kernel of `A` is a maximal proper submodule
(`hasIrreducibleImage_of_isIsomorphicToRange`). Take a commuting square
`A' ∘ T₁ = T₂ ∘ A` where `T₁` is onto and `T₂` is a bijective map of `(𝔤, K)`-modules.
Then `T₂` restricts to a bijection between the ranges of `A` and `A'`. So an isomorphism
with the image of `A'` gives one with the image of `A` (`isIsomorphicToRange_of_square`).

Two presentations of one induced space as spaces of functions on `GL_N(F)` carry the same
Lie algebra action on a common function (`kFiniteLie_coe_congr`). A map into `I(π₁, s₁)`
whose values lie in `I(π₂, s₂)` is therefore also a map of `(𝔤, K)`-modules into
`I(π₂, s₂)` (`exists_retarget`).

Composing a presentation with a holomorphic parameter map `θ₀` makes a value at `θ₀ t` a
value at `t` of the restricted family (`isValueAt_restrictedPresentation`). The
denominator stays nonzero on a dense set by
`Langlands.Analysis.SeveralComplex.dense_ne_zero`.

## The full operator in the segment diagram

`segmentDiagram_isIsomorphicToRange` applies Lemma I.8 (ii) of MW at `t = 0`, in the form
of `DiscreteSeriesSegmentDiagramFor`. Restricting along the holomorphic map `t ↦ λ'(t)`
makes a value `A` of the full operator `N(σww', π', λ'(0))` a value of the restricted
family. The diagram identities at `0` and the pointwise clause of the diagram then show two
things. First, as sets of functions on `GL_N(F)`, the range of `A` equals the range of the
value of `N_σ(0)` on `I(J, 0)`. Second, that value is nonzero, so it is injective when
`I(J, 0)` is irreducible. Retargeted into the target of `A`, it is a `(𝔤, K)`-isomorphism from `I(J, 0)`
onto the range of `A`.

## Copy order and segment order

`flatUniform_isIsomorphicToRange` treats the flattened operator for `k + 1` copies of `π`,
each refined to the discrete series blocks `δ_l`. The parameter is `a + k − c + v_l` at
copy `c` and block `l`, and the permutation refines the reversal of the copies.

The real parts of the parameters decrease along the flattened order because `v` is
antitone and `|v_l| < 1/2` (`antitone_copyExponents`). Discrete series blocks are
tempered because the discrete blocks of the parameter system have exponents of real part
`0` (`isTemperedBlock_of_exists_isDiscreteSeriesBlock`). For `ℝ` this is the first clause of
`IsRealUnitaryDiscreteBlock`; for `ℂ` it holds by definition. So tempered holomorphy gives
holomorphy of the flattened operator.

For the image, the transpose `segmentTranspose` takes the copy order to the segment order.
The proof identifies all data heterogeneously:

- total ranks are equal, since `(k + 1) · ∑ (n_l + 1) = ∑ (k + 1)(n_l + 1)`;
- the block sizes and block representations agree position by position
  (`segmentTranspose_copyPosition`);
- the permutation is the conjugate of the segment reversal by the transpose
  (`segmentTranspose_conjugate`);
- the parameters are the segment parameters for the midpoints `v_l + a + k/2`.

The hypotheses of the segment lemma then hold:

- `λ'(0)` is the segment parameter permuted by the inverse transpose, so it is indexed in
  the flattened copy order, and position by position it equals the flattened parameter,
  whose entry at copy `c` and factor `l` is `v_l + a + k − c` (`hparams`). Since `v` is
  antitone and `|v_l| < 1/2`, its real parts are antitone (`htδ`), and for positions
  `j₁ < j₂` in the flattened copy order `Re(λ'(0)_{j₁} − λ'(0)_{j₂}) ≥ 0 > −1`.
  The bound concerns this order only: in segment order consecutive segments can violate it
  (for two segments with `k = 1`, `a = 0` and `v = 0` the segment-ordered parameter is
  `(1, 0, 1, 0)`, whose middle difference is `−1`);
- the inverse transpose is increasing within each segment
  (`segmentTranspose_symm_increasing`);
- differences of midpoints have real part greater than `−1` because `|v_l| < 1/2`.

Irreducibility of `I(J, 0)` comes from `SegmentHeadProductIrreducibleFor`. The image
statement is carried back to the flattened order by `isIsomorphicToRange_transport`.

## The reduction

`genericSegmentImageFor_of_inputs` applies `RefinedIntertwiningAtPointFor` to the uniform
shape of `k + 1` copies of `π`, refined by `δ` with exponents `v`, with the reversal
permutation and parameter `a + k − j`. Holomorphy of the flattened operator gives
holomorphy of the operator for `π × ⋯ × π`. It also gives, for each value `A`, a commuting
square with the flattened value, where `T₁` is onto and `T₂` is a bijective map of
`(𝔤, K)`-modules.

`SegmentQuotientExistenceFor` supplies segment quotients `J_l`. Every choice of the `J_l`
gives an isomorphism of `J_1 × ⋯ × J_q` with the image of `A`. This product is irreducible
by `SegmentHeadProductIrreducibleFor`, so the kernel of `A` is a maximal proper submodule.
`genericSegmentImageReduction` instantiates this for the parameter systems of `ℝ` and of
`ℂ`.

The proof reuses the ordering lemmas of the module
`Langlands.Representation.NormalizedIntertwining.GenericSegmentImageOrdering`.
