# Unimodularity of the unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeHaarUnimodular` defines one
proposition and supplies no proof of it. It imports only
`Langlands.BaseChange.Unitary.SimilitudeSatake`, where `SimilitudeModel.normalizedHaar` is
defined.

## The statement

`UnramifiedSimilitudeHaarUnimodular D` is a `def` of type `Prop` with explicit parameter
a datum `D : UnramifiedSimilitudeDatum F n`. Here `F` is a characteristic-zero
non-archimedean local field and `n` a positive natural number, with the universe
parameters of the datum left free. Its value is the conjunction

```text
D.base.normalizedHaar.IsMulRightInvariant ∧ D.upper.normalizedHaar.IsMulRightInvariant
```

`SimilitudeModel.normalizedHaar` is Mathlib's `Measure.haarMeasure` normalized to give the
hyperspecial compact open subgroup `K` mass one. It is a left Haar measure on the
similitude group `G`, taken with the Borel structure `SimilitudeModel.borelMeasurableSpace`
that the module makes a local instance. Mathlib's `IsMulRightInvariant μ` means
`∀ g, map (· * g) μ = μ`. The proposition says that the base similitude group over the
quadratic unramified coefficient algebra of `F`, and the similitude group after scalar
extension to the cyclic unramified étale algebra `L` of the datum, are both unimodular.
Their volume-one left Haar measures are then also right invariant.

The proposition covers every datum: split and non-split coefficient algebras, every
cyclic degree, and the case where `L` is a product of fields.

## Mathematical content

Reductive groups over non-archimedean local fields are unimodular, and the similitude
group `GU(h)` of a hermitian form is reductive. One route goes through the modular
character `Δ : G → ℝ_{>0}`, which is a continuous homomorphism. It is trivial on every
compact subgroup, since its image there is a compact subgroup of `ℝ_{>0}`. It is trivial
on the centre, because left and right translation by a central element agree. By the
Cartan decomposition `G = K A K` with `A` a maximal split torus of the similitude group,
it suffices to treat `A`. There an element of `K` that represents the longest Weyl
element carries `t` to the product of the multiplier of `t` and `t⁻¹`, up to the centre.
So `Δ(t) = Δ(t)⁻¹`, and hence `Δ(t) = 1`.

When the coefficient algebra splits, the similitude group is `GL_n × GL_1`. The Library
proves both clauses for a split presentation `P : D.base.SplitCoefficients`, as
`UnramifiedSimilitudeDatum.base_normalizedHaar_isMulRightInvariant` and
`UnramifiedSimilitudeDatum.upper_normalizedHaar_isMulRightInvariant` in
`Langlands.BaseChange.Unitary.SimilitudeSplitHaar`. This module states the proposition
without that hypothesis.

## Use

`RegularStableMatching` in `Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma`
asks for quotient measures `ν` on `H\G` compatible, in the sense of
`Langlands.QuotientIntegration.IsCompatible`, with the volume-one ambient measure and a
Haar measure on a regular centralizer. Compatibility forces the ambient measure to be
right invariant. The right invariance of `ν` and the Weil integral formula give, for every
compactly supported continuous `f` and every `g`,

```text
∫ f(x g) dμ_G(x) = ∫_{H\G} (∫_H f(h x g) dμ_H(h)) dν(Hx) = ∫_{H\G} (∫_H f(h x) dμ_H(h)) dν(Hx) = ∫ f dμ_G.
```

A regular measure is determined by these integrals. So `UnramifiedSimilitudeHaarUnimodular D`
is a necessary condition for the compatible measures that statement requires to exist.
It is also the right invariance of the ambient measure that the Library's existence
theorem `Langlands.QuotientIntegration.compatibleMeasureExists` (in
`Langlands.Analysis.Local.QuotientMeasureExistence`) assumes, together with a regular
two-sided Haar measure on the closed subgroup.
