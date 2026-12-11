# Extending a regular character function from the norm-one group

Let `G = D.rationalInvolution.Points ℝ` be the Harris group, `G₁ = normOne σ` its norm-one
group and `R = harrisSimilitude D C` its real reductive realization. A Harris regular
character function (`RealRepresentation.IsRegularCharacterFunction`) is a function on all
of `G`. It is continuous on the regular semisimple set and exactly `χ⁻¹`-covariant under
the full centre, and it pairs with every Harris test (`KottwitzReal.TestFunction σ χ`) as
the trace of the representation on `G₁`. The module builds such a function from a function
`Θ₁` on `G₁` that is only known through its pairings with tests and its continuity on the
regular set of `R`.

There are two steps. First, pairing with translated tests shows that the trace identities
force `Θ₁` to be covariant under central norm-one points on the regular set: a
distribution with the covariance, continuous on an open set, agrees there pointwise with a
covariant function. Second, `Θ₁` is extended to `G` by `χ⁻¹` along the positive scalars and
by zero off the regular set. The extension is covariant everywhere. When the regular set is
conull, it agrees with `Θ₁` almost everywhere on `G₁`, so the pairings with tests are
unchanged.

## Declarations

- `rightTranslateTest k f`: the right translate `g ↦ f(g k)` of a Harris test by a norm-one
  point `k`, again a Harris test. Smoothness is `IsSmoothReal.comp_mul_right`. Compact
  support on `G₁` is transported by the homeomorphism `g ↦ g k`. Equivariance under the
  positive scalars is unchanged, because the scalars multiply on the left.
- `eqOn_mul_of_hasTraceOn`: let `π` be a representation of `G` on a Hilbert space and let
  `Θ₁` be continuous on an open set `U ⊆ G₁`. Suppose every Harris test `f` makes
  `f Θ₁` integrable and `π(f)` on `G₁` has trace `∫ f Θ₁`. Let `z ∈ G₁` be central in `G`
  and act by a scalar `c₀`, with `z U ⊆ U`. Then `Θ₁(z g) = c₀ Θ₁(g)` for `g ∈ U`. The
  translate `f_z(g) = f(z⁻¹ g) = f(g z⁻¹)` is the Harris test `rightTranslateTest z⁻¹ f`.
  By `HasTraceOn.mul_left_translate` and `HasTraceOn.unique` its pairing with `Θ₁` is
  `c₀ ∫ f Θ₁`. Left invariance of `μ` turns this pairing into `∫ f(g) Θ₁(z g) dμ`. Hence
  `F(g) = Θ₁(z g) − c₀ Θ₁(g)` pairs to zero with every test. `F` is continuous on `U`, so
  `eqOn_zero_of_integral_normOneTest_eq_zero` shows that it vanishes on `U`.
- `scalarCentral_mul`, `scalarCentral_one`: `scalarCentral σ` is multiplicative.
- `normalized_mem_center`: the normalized part of a central element is central.
- `center_eq_scalarCentral_mul_normalized`: in the centre, `z` is the product of its
  scalar part `scalarCentral σ (scale σ z)` and its normalized part.
- `normalized_mul`: `normalized σ (z g) = normalized σ z · normalized σ g` for all `z`,
  `g`. This uses `scale_mul` and the centrality of the scalar points.
- `normalized_normOne`: a norm-one point is its own normalized part.
- `harrisRegularCharacterExtension C χ Θ₁`: the function
  `g ↦ χ(scalarCentral σ (scale σ g))⁻¹ Θ₁(normalized σ g)` when `normalized σ g` is regular
  for `R` (`RealReductiveGroup.IsRegular`), and `0` otherwise. The lemmas
  `harrisRegularCharacterExtension_of_isRegular` and `_of_not_isRegular` unfold it.
- `harrisRegularCharacterExtension_normOne`: on `G₁` the extension equals `Θ₁` at regular
  points and `0` elsewhere.
- `harrisRegularCharacterExtension_mul`: suppose `Θ₁(z g) = χ(z)⁻¹ Θ₁(g)` for every
  norm-one `z` central in `G` and every regular `g ∈ G₁`. Then the extension satisfies
  `Θ(z g) = χ⁻¹(z) Θ(g)` for every `z` in the centre of `G` and every `g ∈ G`. By
  `normalized_mul` the normalized part of `z g` is the product of those of `z` and `g`.
  The normalized part of `z` is central, so it preserves regularity
  (`RealReductiveGroup.isRegular_mul_iff_of_mem_center`). On the regular set the
  covariance follows from `scale_mul` and the factorization
  `χ(z) = χ(scalar part) χ(normalized part)`. Off it both sides vanish.
- `continuousOn_harrisRegularCharacterExtension`: the extension is continuous on the
  regular semisimple set `{γ | IsRegularSemisimple D C γ}` when `Θ₁` is continuous on the
  regular set of `G₁` and `r ↦ χ(scalarCentral σ r)` is continuous. At a regular semisimple
  point the normalized part is regular (`harrisSimilitude_isRegular_normalized`), so there
  the extension agrees with the product formula. That formula is continuous by
  `continuous_scale` and `continuous_normalized`.
- `isRegularCharacterFunction_harrisRegularCharacterExtension`: assume that `Θ₁` is
  continuous on the regular set and covariant there as above, that `μ`-almost every point
  of `G₁` is regular, and that every Harris test pairs with `Θ₁` as the trace of `P` on
  `G₁`. Then the extension is a regular character function of `P` in the Harris sense. On
  `G₁` it agrees with `Θ₁` almost everywhere, so integrability and the integrals are
  unchanged.
