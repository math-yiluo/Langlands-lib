# Twisting normalized induction by a positive character

Module `Langlands.Representation.RealReductive.InducedRepresentationTwist`.

Let `P` be a parabolic pair of a real reductive group `R` with Langlands decomposition
`MAN`, let `σ` be a Hilbert representation of `M = ⁰Z_G(A)`, and let `ν, η ∈ 𝔞*_ℂ`. Let
`c : G →* ℝˣ` be a continuous character with positive values and

`c(exp X) = e^{(ν - η)(X)}` for all `X ∈ 𝔞`.

The module proves that the normalized induced representations `π_{σ,ν}` and `π_{σ,η}`
(`ParabolicPair.normalizedInduction`, realized in the compact picture in `L²(K, σ)`) have the
same space and that `π_{σ,ν}(g) = c(g) π_{σ,η}(g)` there. With `η` the imaginary part of `ν` and
`c` the positive character of `ParabolicPair.exists_positiveCharacter` (module
`Langlands.Representation.RealReductive.SplitPartPositiveCharacter`), this writes the basic
representation `π_{δ,ν}` as the positive twist `c ⊗ π_{δ,η}` of a unitary one. Clozel–Delorme,
*Le théorème de Paley–Wiener invariant pour les groupes de Lie réductifs. II* (1990), printed
p. 194, define the basic representations and note that they are unitary for imaginary
exponents. Their §1.3, printed p. 198, uses the same model: left translation
`(π(g) F)(x) = F(g⁻¹ x)` on smooth functions with `F(g m a n) = a^{-(ν+ρ)} σ(m)⁻¹ F(g)`, and
the compact picture of restrictions to `K`, whose space does not depend on `ν`. Multiplication by
`c` maps the functions for the exponent `ν` to those for `η`; multiplication by `c⁻¹` is its
inverse.

## Smoothness of products with exponential characters

A function `f` on a group `H` is smooth along a family of one-parameter subgroups `γ_i`
(`IsSmoothAlong`) when there is a family `D w` of continuous functions indexed by words
`w = [i₁, …, i_m]`, with `D [] = f`, such that `t ↦ D w (h γ_i(t))` has derivative `D (i :: w) h`
at `t = 0`.

- `twistedDerivativeFamily a w D`: for real numbers `a_i`, the expansion of
  `(γ_{i₁} + a_{i₁}) ⋯ (γ_{i_k} + a_{i_k}) f` along the word `[i₁, …, i_k]`, defined by
  `T [] D = D []` and `T (j :: w) D = a_j T w D + T w (D (j :: ·))`.
- `continuous_twistedDerivativeFamily`: each `T w D` is continuous when every `D w'` is.
- `hasDerivAt_twistedDerivativeFamily`: differentiating `T w D` along `γ_i` gives `T w` of the
  family with `i` prefixed to every word. The proof is by induction on `w`, generalizing over a
  word prefix `u`.
- `IsSmoothAlong.real_smul_of_exp`: if `c : H → ℝ` is continuous and
  `c(h γ_i(t)) = c(h) e^{t a_i}`, then `h ↦ c(h) f(h)` is smooth along the `γ_i` whenever `f` is.
  The derivative family is `w ↦ c · T w D`, by the product rule.

## One-parameter subgroups and positive characters

- `RealReductiveGroup.characterLog_exp_real_smul`: for a continuous real character `χ`, the
  function `t ↦ log |χ(exp(tX))|` is linear in `t`. The logarithm of `χ` is a trace pairing with
  a fixed element of `𝔸` (`RealReductiveGroup.exists_characterLog_trace`).
- `RealReductiveGroup.character_mul_coverOneParameter_id`: for a continuous positive character
  `c` and `X ∈ 𝔤`, `c(h exp(tX)) = c(h) e^{t log c(exp X)}`.

## The twist of induced representations

- `ParabolicPair.twist_mem_normalizedInductionSmooth`: if `F` is a smooth vector of
  `Ind(σ ⊗ e^ν ⊗ 1)`, that is smooth along the one-parameter subgroups and
  `F(g m exp(X) n) = e^{-(ν + ρ)(X)} σ(m)⁻¹ F(g)`, then `x ↦ c(x) F(x)` is a smooth vector of
  `Ind(σ ⊗ e^η ⊗ 1)`. Smoothness comes from `IsSmoothAlong.real_smul_of_exp`. For the
  covariance, `c` is `1` on `M` (`ParabolicPair.character_eq_one_of_mem_zeroLeviSubgroup`)
  and on `N` (the Library's `ParabolicPair.character_eq_one_of_mem_nilradicalSubgroup`, module
  `Langlands.Representation.RealReductive.ParabolicInducingSlice`, for every continuous real
  character), and `c(exp X) e^{-(ν + ρ)(X)} = e^{-(η + ρ)(X)}`.
- `ParabolicPair.exists_normalizedInduction_twist_equiv`: there is an isometric isomorphism
  `e : π_{σ,ν} ≃ π_{σ,η}` with `e (π_{σ,ν}(g) x) = c(g) π_{σ,η}(g) (e x)`. The two
  representation spaces are the same closed subspace of `L²(K, σ)`
  (`ParabolicPair.normalizedInductionSpace_eq`), and `e` is the identity
  (`LinearIsometryEquiv.ofEq`). Since `K ≤ ⁰G`, `c = 1` on `K`. The restriction to `K` of
  `c F` is therefore that of `F`, so `e` sends the image of a smooth vector `F` for `ν` to the
  image of the smooth vector `c F` for `η`. On these images,
  `(c F)(g⁻¹ y) c(g) = c(y) F(g⁻¹ y)` gives the relation. The two sides are continuous
  operators that agree on the dense image of the smooth vectors
  (`ParabolicPair.denseRange_normalizedInductionEmbed`), so they agree everywhere.
