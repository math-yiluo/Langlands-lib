# Twisted matching at an exact regular norm from concordance

Let `F` be a field and `S` a commutative `F`-algebra with an `F`-automorphism `σ` such that
`σ^l = 1`. Let `g ∈ GL_n(F)` be regular semisimple (`IsRegularSemisimple`, separable
characteristic polynomial) and `δ ∈ GL_n(S)` with exact norm: the ordered norm
`cyclicNorm σ l δ = δ σ(δ) ⋯ σ^{l-1}(δ)` equals the scalar extension `baseChange F S n g`.
Assume that `F → S` is injective and that the fixed points of `σ` in `S` are the scalars.

This module turns concordance of test functions at `(δ, g)` in the sense of Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle* (2011),
§I.2.5 (Définition, printed p. 17), the Library's `ConcordAt`, into a twisted matching
`TwistedMatchingVia` (module `TwistedMatchingVia`) through one fixed isomorphism of the
centralizers. It also gives closedness of the relevant orbits, which yields the integrability
that `TwistedMatchingVia` includes.

## Integrability

- `integrable_twistedOrbitFunction_of_isClosedEmbedding`: if the orbit map
  `twistedOrbitFunction θ δ id` from the twisted centralizer quotient to the group is a closed
  embedding, then for every continuous compactly supported `f` the orbit function of `f` is
  continuous with compact support. It is therefore integrable for every quotient measure that
  is finite on compact sets.

## The centralizer isomorphism

- `exactNormGLCentralizerMulEquiv`: the Library's `exactRegularNormCentralizerEquiv` (module
  `ExactRegularNormCentralizer`) with coefficient ring `F` itself, composed with the
  identification `glCentralizer g = Subgroup.centralizer {g}` (`glCentralizer_eq_centralizer`,
  `baseChange_self`). It is the isomorphism from the centralizer of `g` in `GL_n(F)` onto the
  `σ`-centralizer of `δ` in `GL_n(S)` given by scalar extension
  (`exactNormGLCentralizerMulEquiv_apply_val`).
- `continuous_baseChange_of_continuous_algebraMap`: scalar extension `GL_n(F) → GL_n(S)` is continuous when
  `algebraMap F S` is.
- `exactNormGLCentralizerEquiv`: the same map as an isomorphism of topological groups, assuming
  `GL_n(F)` locally compact, Hausdorff and second countable, `GL_n(S)` locally compact and
  Hausdorff, `algebraMap F S` continuous, and `σ` continuous on `GL_n(S)`. Both centralizers
  are closed. The inverse is
  continuous by the open mapping theorem for σ-compact groups
  (`MonoidHom.isOpenMap_of_sigmaCompact`).

## Matching from concordance

`twistedMatchingVia_of_concordAt`: under the hypotheses above, with ambient measures `μF` on
`GL_n(F)` and `μE` on `GL_n(S)`, if `φ` on `GL_n(S)` and `f` on `GL_n(F)` concord at `(δ, g)`,
both orbit maps are closed embeddings, and `f`, `φ` are continuous with compact support, then
`f` and `φ` match through `exactNormGLCentralizerEquiv`:

`TwistedMatchingVia (id) (entrywiseAut σ n) g δ Ψ μF μE f φ`.

Proof. Let `μC` be a right invariant Haar measure on the centralizer of `g` and `μC' = Ψ_* μC`.
Then `μC'` is a Haar measure, and `(μC', μC)` is associated in the sense of
`IsAssociatedMeasure` with conjugator `1`. Indeed `N(δ) = g` exactly, and `Ψ` is scalar
extension, so the image of `μC'` in `GL_n(S)` is the image of `μC` under scalar extension.
`ConcordAt` then gives the equality of the orbital integrals for all compatible quotient
measures. Integrability comes from `integrable_twistedOrbitFunction_of_isClosedEmbedding`,
since compatible quotient measures are regular.

## Closed orbits

- `isClosedEmbedding_glOrbit`: for `K` a Hausdorff topological field with `GL_n(K)` locally
  compact and σ-compact, the conjugacy orbit map of a regular semisimple `g ∈ GL_n(K)` is a
  closed embedding. The conjugacy class is closed (`isClosed_regularSemisimpleOrbit`, a fibre of
  the characteristic polynomial map), and the Library's `isClosedEmbedding_twistedOrbitFunction_id`
  turns a closed orbit into a closed embedding of the quotient.
- `isClosedEmbedding_twistedOrbitFunction_cyclicProduct`: let `κ : H ≃ₜ* (Fin (m + 1) → G)`
  satisfy the shift and wrap relations `κ(σ x)_i = κ(x)_{i+1}` for `i < m` and
  `κ(σ x)_m = τ(κ(x)_0)`. If the `τ`-twisted orbit map of the ordered product
  `β = κ(δ)_0 ⋯ κ(δ)_m` is a closed embedding, so is the `σ`-twisted orbit map of `δ`. In the
  Library's quotient chart `cyclicProductQuotientChart` (module `CyclicProductQuotient`), the
  orbit map of `δ` is `κ⁻¹ ∘ splitProductFiberChart ∘ (U × id)`, where `U` is the orbit map of
  `β` (`cyclicProductQuotientChart_mk`, `cyclicProductAmbientChart_twistedConj`). This is a
  composition of closed embeddings.

## Sources

The matching statement is the comparison of twisted and ordinary orbital integrals for
associated centralizer measures in Henniart–Lemaire (2011), §I.2.5, at an exact norm. There
the σ-centralizer of `δ` is the inner form of the centralizer of the norm, as in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, Lemma 1.1. The module follows no specific published proof. It combines the
Library results named above.
