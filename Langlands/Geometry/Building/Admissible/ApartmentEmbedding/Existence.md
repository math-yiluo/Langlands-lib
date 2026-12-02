# Existence of equivariant embeddings of an apartment

This module, `Langlands.Geometry.Building.Admissible.ApartmentEmbedding.Existence`, proves the
existence half of KP Proposition 14.4.1(1). Take a point `y = h · y₀` of an apartment of `M`
whose torus contains `S`, and suppose its `V(S)`-orbit is `N_G(S)(F)`-stable. Then `y` lies in
the image of a `V(S) ⋊ N_G(S)(F)`-equivariant embedding `A(S) → B(M)`. Declarations are in the
namespace `Langlands.Geometry.Building.ApartmentEmbedding`.

## Contents

Notation: `B_G`, `B_M` are valuation building data with maximal split tori `S`, `S'`. `V(S)^Φ`
is `rootAnnihilator B_G.i`, `y₀ + v` is the chart translate `B_M.chartTranslate h φ y₀ v`, and
`Z = B_G.centralizer.Z` represents `Z_G(S)`. `Z(F)^1` is `rationalCommonNormKernel Z`, the
common kernel of the valuations of the rational characters.

| Lean name | Content |
| --- | --- |
| `exists_pow_eq_map_latticeSection_mul s hT hinj x` | If `T` is a split torus, `s : T → Z` and restriction of rational characters along `s` is injective, then for `x ∈ Z(F)` and `N` the index of the image of that restriction, `x^N = s(c(ϖ)) · k` with `c` a cocharacter of `T` and `k ∈ Z(F)^1` |
| `IsChartMetric.mk_cocharacterMapReal_eq_zero_of_smul_eq` | If `g ∈ M(F)` fixes a point of `B(M)` and acts on a chart by `v ↦ u + v`, then `[φ_* u] = 0` in `V(S')/V(S')^Φ` |
| `chartLinear φ hL` | The linear map `V(S)/V(S)^Φ → V(S')/V(S')^Φ` induced by `φ_*`, given `hL : V(S)^Φ ≤ φ_*⁻¹ V(S')^Φ` |
| `chartPoint h y₀ hL t` | The chart `t ↦ h · (chartLinear φ hL t + y₀)` on `V(S)/V(S)^Φ` |
| `chartPoint_mk`, `chartPoint_zero` | `chartPoint` on the class of `v` is `y₀ + v`, and at `0` it is `h · y₀` |
| `chartLinear_injective`, `chartPoint_injective` | With `e_M` a monomorphism and `IsChartTorusMap B_G B_M e_M 1 h φ`, both maps are injective |
| `IsChartMetric.smul_chartPoint` | If `e_M(n) · (h · y₀) = y₀ + u`, then `e_M(n) · chartPoint t = chartPoint ([u] + n · t)` |
| `translationAction_toNormalizer` | Points of `Z(F)` act trivially on `V(S)/V(S)^Φ` |
| `mk_eq_zero_of_mem_rationalCommonNormKernel` | If `k ∈ Z(F)^1` acts on the chart by `v ↦ u + v`, then `[u] = 0` in `V(S)/V(S)^Φ` |
| `exists_isNormalizerApartmentEmbedding hm hL hfix hφ y₀ hu` | The existence statement (below) |

The hypotheses of `exists_isNormalizerApartmentEmbedding`:

- `hm : IsChartMetric B_M m` (module `ChartMetric`);
- `[Mono e_M.hom.hom]`;
- `hL : V(S)^Φ ≤ (V(S')^Φ).comap φ_*`;
- `hfix`: every algebraically bounded subgroup of `M(F)` fixes a point of `B(M)`;
- `hφ : IsChartTorusMap B_G B_M e_M 1 h φ`, and `hu`: for every `n ∈ N_G(S)(F)` there is
  `u ∈ V(S)` with `e_M(n) · (h · y₀) = y₀ + u`.

Its conclusion: there is `Φ : A(S) → B(M)` with `IsNormalizerApartmentEmbedding B_G B_M e_M Φ`
and `h · y₀ ∈ range Φ`.

## Proofs as implemented

*`exists_pow_eq_map_latticeSection_mul`.* `RenardCartan.pow_index_mem_splitValuationImage`
gives `t ∈ T(F)` whose image `s(t)` has valuation vector `val(x)^N`.
`RenardCartan.exists_rationalCharacterValuation_map_eq` replaces `t` by a lattice point
`c(ϖ)` with the same valuation. Then `k = s(c(ϖ))⁻¹ x^N` lies in the kernel of
`rationalCharacterValuation`, which is `Z(F)^1` (`rationalCharacterValuation_ker`).

*`IsChartMetric.mk_cocharacterMapReal_eq_zero_of_smul_eq`.* By induction,
`g^r · (y₀ + 0) = y₀ + r u` and `g^r · p = p`. By `dist_chartTranslate` and invariance of the
metric, `r ‖[φ_* u]‖ = dist (y₀ + 0) (g^r · (y₀ + 0)) ≤ 2 dist (y₀ + 0) p` for every `r ∈ ℕ`.
So the norm is `0`.

*`chartLinear_injective`* is `mem_rootAnnihilator_of_cocharacterMapReal_mem` (module
`RootAnnihilator`). *`chartPoint_injective`* uses
`KPApartmentData.apartmentMap_injective` (for `B_M.apartment`) and the injectivity of `g ↦ h · g`.
*`IsChartMetric.smul_chartPoint`* is `IsChartMetric.normalizer_smul_chartTranslate_eq`
(module `ChartAgreement`) on classes. *`translationAction_toNormalizer`* is
`normalizerAction_eq_one_of_mem_centralizerPoints`.

*`mk_eq_zero_of_mem_rationalCommonNormKernel`.* The image of `Z(F)^1` in `G(F)` is algebraically
bounded (`ValuationBuildingData.isAlgebraicallyBounded_image_centralizerNormKernel`), hence so
is its image `K` in `M(F)` (`IsAlgebraicallyBounded.image_rationalPointsMap`). By `hfix`, `K`
fixes a point `p`. The previous lemma gives `[φ_* u] = 0`, that is,
`chartLinear φ hL [u] = 0`, and `chartLinear_injective` gives `[u] = 0`.

*`exists_isNormalizerApartmentEmbedding`.* Write `Ψ = chartPoint h y₀ hL`, which is injective.

1. Choose `u(n)` by `hu` and put `D n = [u(n)]`. Then `e_M(n) · Ψ t = Ψ (D n + n · t)`
   (`smul_chartPoint`). Injectivity of `Ψ` gives the cocycle identity
   `D (n n') = D n + n · D n'`.
2. Fix `z₀ ∈ A(S)` and put `c n = D n - (n · z₀ - z₀)`. This is again a cocycle, because
   `n ↦ n · z₀ - z₀` is one (`KPApartmentData.displacement_mul`).
3. *`c` vanishes on `Z(F)`.* `B_G.translation : Z(F) → V(S)` is the Library's lift `−ω_Z` of
   KP's translation. KP's `ν(z) = [B_G.translation z]` is its class in the translation space
   `V(S)/V(S)^Φ` of `A(S)`. For `z ∈ Z(F)`, `z · z₀ = ν(z) + z₀`
   (`B_G.isOmegaCompatible.smul_eq_vadd`). So `c z = δ z := D z - [B_G.translation z]`. The
   source displacement `[B_G.translation z]` is in general nonzero. The claim is that the
   target displacement `D z` equals it. `δ` is a homomorphism `Z(F) → V(S)/V(S)^Φ` because
   `Z(F)` acts trivially there. Then:
   - `δ` vanishes on the lattice points `s(c(ϖ))`. By
     `IsChartTorusMap.latticeSection_smul_chartTranslate` such a point moves `Ψ 0` to
     `Ψ [(-1) ⊗ c]`, so `D (s(c(ϖ))) = [(-1) ⊗ c]`. Also
     `B_G.translation (s(c(ϖ))) = (-1) ⊗ c` in `V(S)` (`translation_latticeSection`), so
     `ν(s(c(ϖ))) = [(-1) ⊗ c]` as well.
   - `δ` vanishes on `Z(F)^1`. There `B_G.translation = 1` (`centralizerTranslation_ker`), and
     `mk_eq_zero_of_mem_rationalCommonNormKernel` applies to `D`.
   - `δ` vanishes on all of `Z(F)`. `Z` is connected reductive
     (`B_G.isConnectedReductive_centralizer`), and `s : S → Z` is a split component of `Z`
     (`B_G.centralizer_isCentral_maximalSplit`, `IsMaximalSplitTorus.isSplitComponent`).
     So restriction of characters along `s` is injective
     (`characterRestrict_injective_of_centralSplitTorusCharacter`) with image of finite index
     `N` (`IsSplitComponent.finiteIndex_range_characterRestrict`). By
     `exists_pow_eq_map_latticeSection_mul`, `N • δ z = δ (z^N) = 0`, and `N ≠ 0`.
4. *`c` factors through `W = N_G(S)(F)/Z_G(S)(F)`.* If `n` and `n'` have the same image in
   `relativeWeylGroup B_G.i`, then `n'⁻¹ n` comes from `Z(F)`
   (`torusCentralizer_carrier_base`, `B_G.centralizer.isRepresentedBy`), and
   `c n = c n' + n' · c (n'⁻¹ n) = c n'`.
5. *Averaging.* `W` is finite (`IsConnectedReductive.finite_relativeWeylGroup`). Let `τ` be
   the average of `c` over `W` (`FiniteQuotientAffineComparison.average`). Then
   `c n + n · τ = τ` for all `n` (`FiniteQuotientAffineComparison.average_spec`).
6. *The embedding.* Put `Φ z = Ψ ((z - z₀) + τ) = h · (chartLinear φ hL ((z - z₀) + τ) + y₀)`.
   - It has the form required by the field `apartment`, with `a z = chartLinear ((z - z₀) + τ) + y₀`.
     `a ([v] + z) = [φ_* v] + a z` holds by linearity.
   - It is `N_G(S)(F)`-equivariant. `n · z - z₀ = n · (z - z₀) + (n · z₀ - z₀)`
     (`KPApartmentData.smul_vadd`), and step 5 gives
     `(n · z - z₀) + τ = D n + n · ((z - z₀) + τ)`. Then step 1 applies.
   - It is injective because `Ψ` is.
   - `Φ (-τ + z₀) = Ψ 0 = h · y₀`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, proof of Proposition 14.4.1(1)
(printed pp.498–499, PDF pp.529–530), the converse direction. KP checks that the preimage `Y` of
an `N_G(S)(k)`-fixed point of `B(M)_S/V(S/A_G)` satisfies Axiom 4.1.4, as follows:

- `N_G(S)(k)` acts on `Y` affinely with the Weyl action as derivative (here step 1, from the
  module `ChartAgreement`);
- `Z_G(S)(k)` therefore acts by translations through a homomorphism `ν`;
- `Z_G(S)(k)¹` fixes a point of `Y` by the Bruhat–Tits fixed point theorem for `B(M)`, hence
  acts trivially (here `mk_eq_zero_of_mem_rationalCommonNormKernel`, using `hfix`);
- the image of `S(k)` in `Z_G(S)(k)/Z_G(S)(k)¹` has finite index, and `S(k)` acts by
  translations by `−ω_S`, so `ν = −ω_{Z_G(S)}` (here step 3).

KP then obtains the embedding from the canonical isomorphism of affine spaces provided by
Axiom 4.1.4. The implemented proof constructs this isomorphism directly. In step 3 it shows
that on `Z_G(S)(F)` the displacement `D` on the chart of `B(M)` agrees with the displacement
`n · z₀ - z₀` on `A(S)`. KP expresses this as the formula `ν = −ω_{Z_G(S)}` for the action on
`Y`. So the defect cocycle `c` vanishes on `Z_G(S)(F)`. In steps 4–6 the proof removes `c` by
averaging over the finite group `W`, which yields the base point `τ`.
