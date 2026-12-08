# Proof of the holomorphy of the Jacquet integrals over `G̃_𝔸(S)` of the flat families

`kpPlaceSetWhittakerHolomorphyStatement` proves `KPPlaceSetWhittakerHolomorphyStatement` from `Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyStatement`. The statement concerns `f ∈ 𝓕_*(ω')` with real exponent `λ`, `η ∈ H̃_𝔸(S)`, and the flat family `f_ν` through `f`. It asserts that the Jacquet integral

`Λ_S(η, f_ν) = ∫_{Y : ñ(Y) ∈ G̃_𝔸(S)} f_ν(η s(w₀)⁻¹ ñ(Y)) ψ(−∑_i Y_(i,i+1)) dY`

(`kpPlaceSetWhittakerIntegral`, `w₀ = Fin.revPerm`) is holomorphic in `ν` on the set where `λ + Re ν` is strictly decreasing. Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984)) prove the absolute convergence of the local Jacquet integrals for dominant data: for non-archimedean fields in §I.3, p. 74, and for the archimedean counterpart in §I.6, pp. 102 and 104. The assertion for the restricted adelic integral over `G̃_𝔸(S)` is a consequence proved here, by bounding the integrand with the adelic Iwasawa weight. The proof takes `S₀ = ∅`.

For the cover and the lifts in the statement, the proof uses the following hypotheses:

- the real exponent `λ` of `ω` (`IsKPEisensteinExponent`);
- the agreement of `ω'` with `ω` on the power-center preimage (`IsKPStarCharacter`);
- the continuity and the inducing laws of `f` (membership in `borelInducedFunctions`);
- both conditions of `η ∈ H̃_𝔸(S)`: `η` lies in the covered torus, and `η` lies in `G̃_𝔸(S)`.

The topology of the cover (`hOpen`, `hπ`) and the compatibility `hσ` of the rational lift with the projection enter through the lift family `ñ`, the continuity of the integrand, the projection formula `map_jacquetPoint` and the section majorant. The analytic estimate applies to any continuous additive character `ψ` and any additive Haar measure `μ`. For positive rank the proof takes the Haar property from `IsCovolumeOneAdeleHaar μ`. The proof does not use the injectivity of `ε`, `IsKPEisensteinCharacter`, `IsKPLocalMaximalAbelianFamily`, the triviality of `ψ` on `K`, the nontriviality of `ψ`, or the covolume-one normalization of `μ`.

## Auxiliary facts on the cover

- `map_borelUnipotentLift`: `p(ñ(X)) = 1 + X⁺`, the upper unitriangular matrix `borelMatrixUpperUnipotent X`. The lift is the ordered product of the column lifts, and each column lift projects to its column block.
- `continuous_weylInversionMatrix` and `continuous_borelUnipotentLift` (for a cover with continuous multiplication) give continuity in the coordinates.
- `isIntegralOutside_mul` and `isIntegralOutside_permutation`: integrality outside `S` (`IsIntegralOutside` of `Langlands.Global.IwasawaWeightPlaceFactorization`) is stable under products and holds for permutation matrices. `mem_integralOutside_of_isIntegralOutside`: if `n(Y)` is integral outside `S`, so are the coordinates `Y`, since they are entries of `n(Y)`.
- `finitePlacesOf S` is the set of finite places whose image among all places lies in `S`. `isIntegralOutside_of_mem_kpPlaceSetCover`: the projection of an element of `G̃_𝔸(S) = kpPlaceSetCover D S` is integral at the finite places outside `finitePlacesOf S`. Off `S` its local components lie in the lifted levels, whose projections are `GL_r(𝒪_v)` at the tame places and trivial elsewhere. The same holds for the inverse.

## Convergence

- `sub_lt_of_dominant`: assume `λ + Re ν` is strictly decreasing. Then the exponent `s = Re ν + λ + ρ` satisfies `s_i − s_j > j − i` for all `i < j`, because `ρ_i − ρ_j = j − i` (`borelRho`).
- `map_jacquetPoint`: `p(η s(P_w)⁻¹ ñ(Y)) = p(η) P_w⁻¹ n(Y)`. Here `p(s(γ))` is the rational matrix `γ` (the hypothesis `hσ`), and `permGL` is the permutation matrix (`permGL_eq_permutation`).
- `mem_integralOutside_of_mem_kpPlaceSetCover`: if `ñ(Y) ∈ G̃_𝔸(S)`, then `Y` is integral at the finite places outside `finitePlacesOf S`.
- `integrableOn_kpPlaceSetWhittakerIntegrand`: if `λ + Re ν` is strictly decreasing, the Jacquet integrand is integrable on `{Y | ñ(Y) ∈ G̃_𝔸(S)}`. The integrand is continuous, hence measurable. On the larger, measurable set of coordinates integral outside `S' = finitePlacesOf S`, its norm satisfies the following.
  - `‖f_ν(g)‖ = iwasawaWeight(Re ν)(p g) · ‖f(g)‖` (`flatBorelFamily_eq_borelIwasawaHeightCharacter`, `norm_borelIwasawaHeightCharacter`), and `|ψ| = 1`.
  - The point `g = η s(w₀)⁻¹ ñ(Y)` has `p g = p(η) P_(w₀)⁻¹ n(Y)`, which is integral outside `S'`. So `‖f(g)‖ ≤ M · iwasawaWeight(λ + ρ)(p g)` by `kpStarSection_exists_norm_le_iwasawaWeight`.
  - `iwasawaWeight_add` combines the two weights into `iwasawaWeight(s)(p g)`.
  - `p(η)` is diagonal, so `iwasawaWeight_mul_left` gives `iwasawaWeight(s)(p g) = C · iwasawaWeight(s)(P_(w₀)⁻¹ n(Y))`.

  The bound `M · C · iwasawaWeight(s)(P_(w₀)⁻¹ n(Y))` is integrable on that set by the adelic Gindikin–Karpelevich convergence `integrableOn_iwasawaWeight`, applied with `sub_lt_of_dominant`.

## Holomorphy

- `isOpen_setOf_strictDecreasing`: the set of `ν` with `λ + Re ν` strictly decreasing is open.
- `differentiableOn_kpPlaceSetWhittakerIntegral` follows the proof of `differentiableOn_borelIntertwiningIntegral_flatBorelFamily`, for the measure restricted to `{Y | ñ(Y) ∈ G̃_𝔸(S)}`:
  - For every `Y`, the integrand is entire in `ν`.
  - Around `ν₀`, take a box of half-width `δ` inside the open set. The integrand at any `ν` of the box is bounded by the sum of the norms of the integrands at the `2^r` vertices of the box (`norm_flatBorelFamily_le_sum_vertices`). That sum is integrable by `integrableOn_kpPlaceSetWhittakerIntegrand`.
  - `differentiableOn_integral_of_locally_integrable_bound` then gives the complex differentiability of the integral.
- `kpPlaceSetWhittakerHolomorphyProperties_succ` gives `KPPlaceSetWhittakerHolomorphyProperties` for covers of `GL_(m+1)`, with `S₀ = ∅`.
- `kpPlaceSetWhittakerHolomorphyStatement` splits on the rank. For `r = 0` the parameter space `Fin 0 → ℂ` is a single point, and every function on it is differentiable (`differentiable_of_subsingleton`). For `r = m + 1` it applies `kpPlaceSetWhittakerHolomorphyProperties_succ`, with the Haar property of the covolume-one measure.
