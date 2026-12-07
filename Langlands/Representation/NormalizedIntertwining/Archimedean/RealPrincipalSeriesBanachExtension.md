# The Banach extension property of real principal series

The module `Langlands.Representation.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension`
proves the Banach extension property `PrincipalSeriesBanachExtension` (module
`PrincipalSeriesBanachExtension`) for the minimal principal series of `GL_{r+1}(ℝ)` attached to a
list of `r + 1` real characters, and for every principal series of `GL_0(F)`.

## Setting

`PrincipalSeriesBanachExtension F n χ` says the following. Let `E` be a complex Banach space,
`R` a jointly continuous representation of `GL_n(F)` on `E`, and `f` a `(𝔤, K)`-intertwiner from
the `K`-finite functions of `principalSeries F n χ` into the smooth vectors
`DerivativeSmoothVectors (matrixModel F n) R`. Then `f` extends to a complex-linear map `T` from
all smooth functions of `principalSeries F n χ` to `E`. The map `T` intertwines right translation
with `R` and satisfies `‖T h‖ ≤ C * B` whenever `B` bounds `|R(X_1) ⋯ R(X_l) h|` on `K` for every
word `[X_1, …, X_l]` of a fixed finite set `S`.

For real groups the Library writes a list of real characters as `cs : List RealCharacterData`;
`cs.map RealBlock.character` is the corresponding list of blocks, all of size one,
`realStandardModule n ds` is the real standard module of a block list `ds`, and
`realPositionCharacter ds` is its sequence of position characters. `RealStandardCompactBanach`
(namespace `Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach`) is the completion of
a real standard module in the sup norm on `K = O(n)`. Its carrier `Carrier n ds` is the closure
of the compact restrictions in `C(O(n), ℂ)`, `embed ds` is the restriction map, and
`representation ds` is right translation.

## Declarations

In the namespace `Langlands.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension`:

Rank zero, for any `RCLike` field `F`:

- `subsingleton_generalLinear_zero`: `GL_0(F)` is trivial (an instance).
- `mem_kFiniteVectors_zero`: every function on `GL_0(F)` is `K`-finite.
- `principalSeriesBanachExtension_zero χ`: `PrincipalSeriesBanachExtension F 0 χ` for every `χ`
  and every universe of Banach spaces.

Standard modules of characters, for any `n`:

- `isCharacterList_map_character cs`: `cs.map RealBlock.character` is a list of characters
  (`IsCharacterList`).
- `kFiniteStandardEquiv cs`: the complex-linear equivalence between the `O(n)`-finite functions
  of `realStandardModule n (cs.map RealBlock.character)` and those of
  `principalSeries ℝ n (realPositionCharacter (cs.map RealBlock.character))`. It comes from the
  equality of the two spaces of functions (`realStandardModule_eq`), so it is the identity on
  functions.
- `kFiniteStandardEquiv_apply_coe`: the function underlying `kFiniteStandardEquiv cs w` is the
  function underlying `w`.
- `kFiniteStandardEquiv_realStandardRep` and `kFiniteStandardEquiv_realStandardLie`: the
  equivalence carries the `O(n)`-action `realStandardRep` to `principalSeriesRep`, and the action
  of `1 ⊗ X` by `realStandardLie` to the action by `principalSeriesLie`, for real matrices `X`.

The real case, with `n = r + 1` and `ds = cs.map RealBlock.character`:

- `seminorm_finsetSum_apply`: a finite sum of seminorms is evaluated termwise.
- `iteratedLieDerivative_embed ds Xs f`: the iterated Banach Lie derivative along a word `Xs` of
  `embed ds f` is `embed ds f'` for a standard-module vector `f'` whose function is the iterated
  right derivative `iteratedRightDerivative ℝ Xs f`.
- `norm_embed_le ds f hB`: if `|f(k)| ≤ B` for all `k ∈ O(r + 1)`, then `‖embed ds f‖ ≤ B`.
- `derivativeCLM_nil_representation R g y`: evaluating a smooth vector (the empty-word derivative
  map `derivativeCLM I R []`) commutes with the action of `g`.
- `principalSeriesBanachExtension_succ cs hcs`: if `cs.length = r + 1`, then
  `PrincipalSeriesBanachExtension ℝ (r + 1) (realPositionCharacter (cs.map RealBlock.character))`
  for every universe of Banach spaces.

The module also declares two private local instances that give `Carrier m ds` the norm and
normed-space structure of a submodule of `C(O(m), ℂ)`. They prevent instance search from timing
out on the C⋆-algebra structures of the ambient space of continuous functions.

## Proof

Rank zero. `GL_0(F)` has one element, so every function on it is `K`-finite and is a scalar
multiple of any function that does not vanish at `1`. Put `T = derivativeCLM [] ∘ f ∘ incl`,
where `incl` views a function as a `K`-finite function, and `S = {[]}`. Translation is trivial.
If some `h₀` has `h₀(1) ≠ 0`, take `C = ‖T h₀‖ / |h₀(1)|`. Then `h = (h(1) / h₀(1)) • h₀`, so
`‖T h‖ = C · |h(1)| ≤ C · B` by the bound for the empty word at `k = 1`. Otherwise every vector
is zero and `C = 0` works.

Real case. Transport `f` along `kFiniteStandardEquiv cs` to a `(𝔤, K)`-intertwiner `f'` from
the `O(r + 1)`-finite functions of the real standard module. Applied to `f'`, the Library
theorem `realPrincipalSeriesSmoothExtension_of_wordBound` gives a continuous linear map
`T₀ : DerivativeSmoothVectors I R₀ → DerivativeSmoothVectors I R`, where
`R₀ = RealStandardCompactBanach.representation ds`. The theorem takes as input
`realPrincipalSeriesWordBound_of_compactDirac` applied to the compact Dirac sequence
`realStandardCompactDirac`. The map `T₀` intertwines the two actions of `GL_{r+1}(ℝ)` and agrees
with `f'` on the `O(r + 1)`-finite vectors. Set `L = derivativeCLM I R [] ∘ T₀` and
`T = L ∘ derivativeEquiv ds`. Here `RealStandardCompactBanach.derivativeEquiv ds` identifies the
smooth functions of the real standard module with the smooth vectors of `R₀`, and the
principal series is identified with the real standard module by `realStandardModule_eq`.

- On `K`-finite vectors, `derivativeEquiv` agrees with `compactFiniteEquiv`
  (`compactFiniteEquiv_val`), so `T` agrees with `derivativeCLM [] ∘ f`.
- `T` intertwines right translation with `R` by `derivativeEquiv_translate`, the equivariance
  of `T₀` and `derivativeCLM_nil_representation`.
- `L` is continuous for the topology of the word seminorms
  (`withSeminorms_wordSeminormFamily`). So `Seminorm.bound_sum_of_continuous` gives a finite set
  `S` of words and `C` with `‖L x‖ ≤ C · Σ_{Xs ∈ S} p_Xs(x)`, where
  `p_Xs(x) = ‖iteratedLieDerivative I R₀ Xs x‖`. For `x = derivativeEquiv ds h` the underlying
  Banach vector is `embed ds h` (`toSmooth_derivativeEquiv`). By `iteratedLieDerivative_embed`
  and `norm_embed_le`, `p_Xs(x)` is at most the sup over `O(r + 1)` of the iterated right
  derivative of `h` along `Xs`, hence at most `B`. Therefore `‖T h‖ ≤ (C · |S|) · B`.

## Origin

The real case packages the Library's extension theorem for real principal series
(`realPrincipalSeriesSmoothExtension_of_wordBound`, the Casselman–Wallach extension of
`(𝔤, K)`-maps from principal series to smooth vectors via a compact Dirac sequence) into the
model-free form `PrincipalSeriesBanachExtension`. The rank-zero case is elementary.
