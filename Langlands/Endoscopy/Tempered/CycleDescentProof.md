# Simple descent for twisted cyclic products

`Langlands.Endoscopy.Tempered.cycleDescent` proves
[`CycleDescentStatement`](CycleDescentStatement.md). The ordered product sends
cyclically twisted conjugacy classes on `G^{m+1}` bijectively to `θ`-twisted
classes on `G`. On test functions, a match for the ordered convolution on `G`
is a match for the corresponding tensor on the product. The proof also keeps
track of a prescribed linear evaluation when taking linear combinations of
these matches.

The algebraic comparison follows Kaletha–Mínguez–Shin–White, *Endoscopic
classification of representations: inner forms of unitary groups*,
arXiv:1409.3731 (2014), source `kmsw-1409-3731`, `chap1param.tex` (SHA-256
`77eb46977afe6ef64a256571619807af3856669f68377417292064d6b58169e5`),
“Simple descent for twisted endoscopy” (`sec:prelsimp`). The proof derives the
conjugation identity `eq:prelsimpconj` for any group endomorphism. It takes the
norm relation on the product to be the pullback by the ordered product and
uses the transfer-factor identity `eq:prelsimptf` **as a hypothesis at the
representatives**. The analytic argument works with the supplied transfer data,
centralizer and quotient measures, and stable orbital integrals.

## Twisted classes and norms

The lemmas below are in `Langlands.Endoscopy.Tempered.CycleDescent`. Write
`P δ = (List.ofFn δ).prod = δ₀ ⋯ δₘ` for `δ : Fin (m + 1) → G`. The shift sends
`(x₀, …, xₘ)` to `(x₁, …, xₘ, θ x₀)`, and the Library conjugates by
`x⁻¹ δ (cycleShift θ m x)`.

For `i < m` the conjugated entries are `xᵢ⁻¹ δᵢ xᵢ₊₁`. By induction on the
length, `consecutiveProduct` cancels the adjacent conjugating factors. Splitting
off the last entry `xₘ⁻¹ δₘ θ(x₀)` with `ofFn_prod_succ_last` then gives

\[
 P(x^{-1}\delta\,\mathrm{cycleShift}(\theta,m)(x))
   = x_0^{-1}P(\delta)\theta(x_0).
\]

This is `ofFn_prod_twistedConj`. To recover the source's convention,
`rev_finRotate_symm` conjugates the inverse rotation to the forward rotation by
`Fin.rev`. Thus `kmswShift_rev` moves the twisted coordinate from the first
place to the last under reversal, and `kmswProduct_rev` turns the source's
reverse product into `P`. Using the reversed tuple of inverses of `h` for `x`
gives `kmswProduct_twistedConj`, with `hₙ` on the left and `θ(hₙ⁻¹)` on the
right as in `eq:prelsimpconj`.

The tuple `Fin.snoc 1 g` has product `g` by `ofFn_prod_snoc_one`. For a general
`δ`, take `xₖ` to be the inverse of the product of its first `k` entries. Then
`x₀ = 1`. The recurrence `List.prod_take_succ` cancels every entry before the
last and leaves `P δ` in the last place. This proves `twistedConjugate_snoc`,
including the case `m = 0`.

A conjugator of two tuples gives a conjugator of their products by projection
to coordinate zero. Conversely, a conjugator of the products gives a constant
tuple conjugating their normal forms. Symmetry and transitivity of twisted
conjugacy now give `twistedConjugate_iff`. Applying this equivalence in the
larger group and commuting `ι` with products by `ofFn_prod_map` proves the
geometric clause. This calculation only uses multiplicativity of `ι`.

For each `γ`, `classSystem` uses the equivalence of classes and the given
bijection `e γ` of representative indices. An index `r` witnessing the norm
relation for `P δ` lifts to `(e γ).symm r` for `δ`, and an index for `δ`
descends by `e γ`. Two conjugate lifted representatives have conjugate
products. Irredundancy on `G` and injectivity of `e γ` identify their indices.

## Measures and orbital integrals

`continuous_cycleShift` checks continuity coordinate by coordinate.
For the centralizer isomorphism `e = cycleCentralizerEquiv θ m δ`,
`centralizerMeasure_map` pushes the given Haar measure forward by `e.symm`.
The result is Haar by `isHaarMeasure_map`. Right multiplication by `g` after
`e.symm` is `e.symm` after right multiplication by `e g`, so right invariance
passes to the pushforward. Mapping back by `e` recovers the original measure
by `Measure.map_map` and `e ∘ e.symm = id`.

The proof uses the identity chart on `G^{m+1}` in two separate arguments.

* For `orbitalIntegral_piTensor`, the shift and wrap equations are
  `cycleShift_castSucc` and `cycleShift_last`. With the compatible quotient
  measures, corresponding centralizer measures and closed orbit embedding for
  `P δ`, the [cyclic product integral formula](../../BaseChange/CyclicProductConvolution.md)
  `cyclicProductConvolutionOrbitalIntegral_eq` computes the orbital integral
  of a pure tensor at `δ` as the orbital integral of the fibre convolution at
  `P δ`. The [fixed-product integral](../../BaseChange/SplitMatchingConvolution.md)
  `integral_splitProductFiber` identifies this convolution pointwise with
  `convolutionProduct μ ψ` in increasing index order.
* For additivity, `analyticDescent` proves integrability for every product
  test at each representative. By `isClosedEmbedding_twistedOrbitFunction_cyclicProduct`,
  the closed orbit embedding for the ordered product gives a closed embedding
  for the cyclic orbit map. The product datum's normalization makes its quotient
  measure regular, hence finite on compact sets. The lemma
  `integrable_twistedOrbitFunction_of_isClosedEmbedding` now applies to the
  continuous compactly supported test. Both lemmas are in
  [ExactNormTwistedMatching](../../BaseChange/ExactNormTwistedMatching.md).

## From tensors to all tests

`analyticDescent` rewrites the product of each `D'.rep γ r` as `D.rep γ (e γ r)`
to obtain the required normalization and closed orbit hypotheses. Reindexing
the finite sum by `Fintype.sum_equiv` reduces matching to equality of summands.
For each summand, `orbitalIntegral_piTensor` identifies the integrals. The
factor pullback, the assumed factor identity and `kmswProduct_rev` identify
the factors. This proves matching for a pure tensor with the same endoscopic
test as for its convolution.

The orbit function preserves zero, sums and scalar multiples by evaluation
on quotient representatives. The lemmas `TwistedTransferDatum.matches_zero`,
`matches_add` and `matches_smul` combine this with linearity of the stable
orbital integrals and the finite sums. In particular `integral_add'` uses the
integrability just proved for both summands.

Two applications of `Submodule.span_induction` finish the proof.

1. For a pair `(f, z)` in the stated span, a generator has a witness `h` by the
   tensor calculation. Zero, addition and scalar multiplication act on the
   witnesses themselves. Linearity of `S` preserves `S h = z` at each step.
   The corollary `cycleMatch_realization` expresses this conclusion using
   [`CycleMatch`](CycleExtensionStatement.md) for a totally disconnected group.
2. For existence, [`SchwartzBruhat.span_piTensor`](../../HarmonicAnalysis/SchwartzBruhatPiTensor.md)
   puts every product test in the algebraic span of pure tensors. By hypothesis
   every test on `G` has a match. Applying this hypothesis to `convolutionProduct μ ψ`
   gives a witness for the generator `SchwartzBruhat.piTensor ψ` by the tensor
   calculation. The same linearity lemmas give a witness for the full test.
