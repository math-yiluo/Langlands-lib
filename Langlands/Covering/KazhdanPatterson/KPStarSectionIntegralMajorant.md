# Spherical majorization of the sections of `𝓕_*(ω')` at `S`-integral points

This module concerns the number field cover `G̃_𝔸` of `GL_(m+1)(𝔸_K)` given by restricted product cocycle data `D`, with projection `p = kpNumberFieldAdelicProjection D`. It bounds the sections of the space `𝓕_*(ω')` of Kazhdan and Patterson (*Metaplectic forms*, §II.1, p. 109). These are the elements of `borelInducedFunctions` for a quasicharacter `ω'` of a subgroup `H` with `kpPowerCenterPreimage D c ≤ H ≤ borelPreimage p`, satisfying `IsKPStarCharacter`. The bound is by a multiple of the adelic Iwasawa weight, at the points whose projection is integral outside a finite set of finite places.

## Main result

`kpStarSection_exists_norm_le_iwasawaWeight`: let `l` be a real exponent of `ω` (`IsKPEisensteinExponent D c ω l`), let `f ∈ 𝓕_*(ω')`, and let `S` be a finite set of finite places. Then there is `M > 0` such that

`‖f x‖ ≤ M · iwasawaWeight K (m + 1) (l + ρ) (p x)`

for every `x` with `IsIntegralOutside S (p x)`, where `ρ = borelRho (m + 1)`.

## Proof

- `‖f‖` is constant on the fibres of `p`. The central coefficients act through `ω'`, which agrees there with `ω` (`IsKPStarCharacter`). By `IsKPEisensteinExponent` and `borelHalfModulus_of_map_eq_diagonal`, these values have absolute value one. So `‖f‖ = N ∘ p` for a function `N` on `GL_(m+1)(𝔸_K)`, which is continuous because `p` is a surjective local homeomorphism.
- `f` is left invariant under the lifts of the upper unipotent group. The block lifts of `U.lift` preserve `f`, and these blocks generate the upper unitriangular matrices (`upperUnipotent_mem_of_blockUnipotent`).
- Take an Iwasawa factorization `p x = b k` with `b` upper triangular and `k ∈ standardCompact K (m + 1)` (`exists_isStandardIwasawaFactorization`), and let `t` be the diagonal of `b`. Since `p x` is integral outside `S`, so is `b = (p x) k⁻¹`, and the diagonal ideles `t_i` have norm one at the finite places outside `S`.
- `Langlands.Global.SUnitIdelePowerRemainders.exists_isCompact_sUnit_power_remainders` writes `t_i = s_iⁿ q_i`, with `q_i` in a fixed compact set `C`. The diagonal matrix of the `s_iⁿ` lies in `kpPowerCenterImage`, and so lifts to an element `m₀` of `kpPowerCenterPreimage D c`. Then `x = u · m₀ · y` with `u` a unipotent lift and `p y = diag(q) k`.
- `p y` lies in the compact set `diag(C^(m+1)) · standardCompact`. So `‖f y‖ ≤ M₀` for a constant `M₀` independent of `x`, by continuity of `N`.
- The law of `f` under `kpPowerCenterPreimage` gives `‖f(m₀ y)‖ = ∏_i |s_iⁿ|^(l_i + ρ_i) ‖f y‖`. Here `ω` contributes `|·|^l` by `IsKPEisensteinExponent`, and the half modulus contributes `|·|^ρ`. Moreover `∏_i |s_iⁿ|^(l_i + ρ_i) = iwasawaWeight (l + ρ) (p x) · ∏_i |q_i|^(-(l_i + ρ_i))`. The last factor is bounded on `C^(m+1)` by continuity. This gives the bound with `M = max 1 M₀ · max 1 M₁`.
