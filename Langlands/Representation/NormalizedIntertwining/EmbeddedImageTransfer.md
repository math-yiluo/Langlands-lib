# Images of composed operators through embedded induced representations

Module `Langlands.Representation.NormalizedIntertwining.EmbeddedImageTransfer`.

The statements hold for any block shapes and any rational families. They are used in the
surjectivity part of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.8,
Lemma (ii), pp. 634–638, where the image of `N(ww', δ', λ'(0))` is computed by composing
operators and identifying, at each step, the restriction of the next operator to the current
image with an operator between products of Speh representations (modules
`EmbeddedImageFactorization`, `SegmentRunMoveGeneric`, `SegmentRunMergeGeneric`, `SegmentRunSwapGeneric`).

## Compact restrictions

`chartRange T B π` is the space of restrictions to `K = GL_N(O_F)` of sections of
`I(π, s)`. It does not depend on `s`, because `extendParameter` changes the parameter of a
section and keeps its restriction to `K` (`compactRestriction_mem_chartRange`,
`exists_compactRestriction_eq`).

`exists_chart_leftInverse`: let `E(t) : I(J₁, μ₁(t)) → I(π₁, θ₁(t))` be injective
intertwining maps that act on restrictions to `K` by one linear map `e`. Then `e` is
injective on `chartRange T C₁ J₁`, so it has a linear left inverse there.

## The transfer

`embeddedImage_transfer` takes rational families (`RationalFamily`, module `Basic`) in a parameter
`t ∈ ℂ^ι`:
`X : I(π₀) → I(π₁)`, `Y : I(π₁) → I(π₂)`, `Z : I(π₀) → I(π₂)` and `M : I(J₁) → I(J₂)`,
and intertwining maps `E_k(t) : I(J_k, μ_k(t)) → I(π_k, θ_k(t))` (`k = 1, 2`). Both `E₁` and
`E₂` act on restrictions to `K` by fixed chart maps `e₁` and `e₂` (independent of `t`); only
`E₁(t)` is required to be injective.

Notation: for a family `X`, `X(t)` is its numerator `X.num t`, `den_X(t)` its denominator,
and at a point `t₀` where `X` is regular (`den_X(t₀) ≠ 0`) its value is
`X.value(t₀) = den_X(t₀)⁻¹ · X(t₀)`. The hypotheses are:

- the cleared composition `den_Z(t) · Y(t) ∘ X(t) = den_X(t) den_Y(t) · Z(t)` for all `t`;
- the cleared identification
  `a(t) den_Y(t) · E₂(t) ∘ M(t) = b(t) den_M(t) · Y(t) ∘ E₁(t)` for all `t`, with regular
  functions `a`, `b` of the parameter;
- every numerator `X(t)` takes values in the image of `E₁(t)`;
- at `t₀`: `X`, `Z`, `M` are regular, `a(t₀)` and `b(t₀)` are nonzero, `M.value(t₀)` is
  surjective, and the image of `X.value(t₀)` contains the image of `E₁(t₀)`.

The conclusions are that every numerator `Z(t)` takes values in the image of `E₂(t)`, and
that the image of `Z.value(t₀)` contains the image of `E₂(t₀)`.

## Proof

Write `G(t) = E₁(t)⁻¹ ∘ X(t)`. On restrictions to `K` it is `l ∘ X_K(t)`, where `X_K` is the
chart numerator of `X` and `l` is the left inverse above. Where `den_Y(t) ≠ 0`, the two
cleared identities give

`a(t) den_Z(t) · E₂(t) ∘ M(t) ∘ G(t) = b(t) den_M(t) den_X(t) · Z(t)`.

Fix a restriction `φ` of a section. Both sides, applied to `φ` on the compact chart, are
entire families in `t` (`isEntireFamily_chartNumerator`,
`isEntireFamily_chartNumerator_comp`). The set `den_Y ≠ 0` is open and nonempty, so the
identity theorem (`IsEntireFamily.eq_zero_of_eqOn_open`) gives the identity at every `t`.
Injectivity of restriction to `K` then gives it on sections.

At `t₀` let `g₂` be a section of `I(J₂)`. By the surjectivity and covering hypotheses,
choose `g₁` with `M.value(t₀) g₁ = g₂` and `f₁` with `X.value(t₀) f₁ = E₁(t₀) g₁`; in
numerators, `M(t₀) g₁ = den_M(t₀) · g₂` and `X(t₀) f₁ = E₁(t₀)(den_X(t₀) · g₁)`. Applying the
identity at `t₀` to `f₁` and dividing out the nonzero denominators `den_X(t₀)`, `den_M(t₀)`,
`den_Z(t₀)` and `b(t₀)` gives `Z.value(t₀) f₁ = (a(t₀)/b(t₀)) · E₂(t₀) g₂`. Rescaling `f₁` by
`b(t₀)/a(t₀)` gives `Z.value(t₀)((b(t₀)/a(t₀)) · f₁) = E₂(t₀) g₂`.

For the inclusion at every `t`, consider the chart vectors `Z_K(t) φ` of the numerator modulo
the subspace `e₂(chartRange T C₂ J₂)`. They vanish where `b den_M den_X ≠ 0`, an open set
containing `t₀`, hence everywhere. A chart vector in that subspace is the restriction of
`E₂(t) g` for a section `g`, so every numerator `Z(t)` takes values in the image of `E₂(t)`.
