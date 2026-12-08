# When is a twist of a Hecke character trivial?

Module `Langlands.Global.Hecke.HeckeTrivialTwist`, namespace `Langlands.Global.HeckePoles`.

Let `χ` be a Hecke character of a number field `K` (`HeckeCharacter K`, with idele character
`χ.onIdeles`, finite components `χ.finiteComponent v` and archimedean components presented by
real data `dR` and complex data `dC`), and let `s : ℂ`. The idele character
`x ↦ χ(x) ‖x‖^s`, with `‖x‖ = IdeleAbsoluteValue.full K x`, is trivial exactly when `χ` is a
power `‖·‖^{-s}` of the idele norm. This is one of the two cases in which the completed Hecke
`L`-function of `χ` has a pole at `s`; the other is that `χ(x) ‖x‖^s = ‖x‖` for every idele `x`.
The module turns triviality into three conditions on the data that enter the theta series of
`χ`:

1. every finite component of `χ` has multiplicative conductor zero;
2. `χV y · N(y)^s = 1` for every `y` of nonzero norm in the mixed space `V = mixedSpace K`, where
   `N = mixedEmbedding.norm` and `χV = mixedChar dR dC`;
3. `classFactor χ d s = 1` for every finite divisor `d`.

## Provenance

Internal. Two standard facts underlie it. An idele character factors as a product of local
characters. An unramified local character is determined by its value at a uniformizer. Tate's
thesis (J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, 1950, printed
in Cassels–Fröhlich, *Algebraic Number Theory*, 1967) uses both. The precise formulation through `mixedChar`, `classFactor` and `ideleDivisor` is specific
to the Library's construction of the theta series of `χ`.

## Definitions

The mixed-space character `χV = mixedChar dR dC` is `HeckeAssembly.mixedChar` from
`Langlands.Global.Hecke.HeckeClassMellin`: the function `Hecke.mixedCharFun` built from the
parities and exponents of `dR` and the weights and exponents of `dC`.

- `infiniteIdeleOf y`, for a unit `y` of `V`: the idele whose archimedean component is `y`
  (transported along `InfiniteAdeleRing.ringEquiv_mixedSpace`) and whose finite part is `1`.

## Main results

- `finiteComponent_eq_zpow`: if `χ_v` has conductor zero, then
  `χ_v(y) = χ_v(π_v) ^ ord_v(y)` for every unit `y` of the completion, where `π_v` is
  `uniformizerUnit (topologicalData v)`.
- `norm_cpow_neg_eq_prod`: for a finite divisor `d` and a finite set `S` of places containing its
  support, `Nm(d)^{-s} = ∏_{v ∈ S} q_v^{-s d(v)}`, written with the local spectral variables
  `spectralVariable (topologicalData v) s = q_v^{-s}`.
- `ideleDivisor_eq_zero_of_notMem`, `support_ideleDivisor_subset`: the divisor of an idele `x`
  vanishes outside `nonunitPlaces x`.
- `onIdeles_mul_cpow_eq` (the twisted character in coordinates): if every finite component of
  `χ` has conductor zero, then for every idele `x`
  `χ(x) ‖x‖^s = (χV(x_∞) · N(x_∞)^s) · classFactor χ (ideleDivisor x) s`,
  where `x_∞ = mixedInfiniteUnit x`. The real and complex presentations `hR`, `hC` are
  hypotheses.
- `conductor_eq_zero_of_trivial`: if `χ‖·‖^s` is trivial, every finite component of `χ` has
  conductor zero.
- `classFactor_eq_one_of_trivial`: if `χ‖·‖^s` is trivial, `classFactor χ d s = 1` for every
  finite divisor `d`.
- `mixedInfiniteUnit_infiniteIdeleOf`, `ideleDivisor_infiniteIdeleOf`: `infiniteIdeleOf y` has
  archimedean component `y` and divisor `0`.
- `mixedChar_mul_cpow_of_trivial`: if `χ‖·‖^s` is trivial, `χV y · N(y)^s = 1` for every `y`
  with `N y ≠ 0`.
- `trivial_iff` (triviality criterion): `χ‖·‖^s` is trivial if and only if conditions 1–3
  above hold.

## Implemented proof

- `finiteComponent_eq_zpow`: write `y = π^k · (π^{-k} y)` with `k = ord_v(y)`. The second factor
  has order zero (`ord_uniformizerUnit_zpow_inv_mul`), so `χ_v` is `1` on it
  (`character_eq_one_of_conductor_eq_zero`).
- `norm_cpow_neg_eq_prod`: `Nm(d) = ∏_{v ∈ supp d} (absNorm v)^{d(v)}` by definition. Take the
  complex logarithm of this positive real product, turn it into a sum, and exponentiate term by
  term. The local terms match `spectralVariable_zpow`, because the residue cardinality is
  `absNorm v` (`HeckeEulerProduct.residueCardinality_eq`). Extending from the support to `S`
  only adds factors equal to `1`.
- `ideleDivisor_eq_zero_of_notMem`: off `nonunitPlaces x`, both `x_v` and `x_v⁻¹` are integral,
  so `x_v` is an integral unit and its valuation is `1`.
- `onIdeles_mul_cpow_eq`: let `S` be the union of `multiplicativeIntegralControl χ` and
  `nonunitPlaces x`. By `character_eq_mixed_mul_finite`,
  `χ(x) = χV(x_∞) ∏_{v ∈ S} χ_v(x_v)`. By `full_eq_mixed_mul_divisor_norm_inv`,
  `‖x‖ = N(x_∞) Nm(div x)^{-1}`, so `‖x‖^s = N(x_∞)^s · Nm(div x)^{-s}`, and
  `norm_cpow_neg_eq_prod` expands the last factor over `S`. Each local factor is
  `χ_v(x_v) = χ_v(π_v)^{div(x)(v)}` (`finiteComponent_eq_zpow` and `ideleDivisor_apply_eq_ord`).
  The class factor is the product over `supp(div x) ⊆ S` and also extends to `S`. Distributing
  the powers over the products (`mul_zpow`, `Finset.prod_mul_distrib`) finishes the proof.
- `conductor_eq_zero_of_trivial`: for an integral unit `a` at `v`, the idele
  `finiteIdeleInclusion K v a` has norm `‖a‖_v = 1`, so triviality gives `χ_v(a) = 1`. Thus `χ_v`
  is unramified, and `multiplicativeConductor_eq_zero_of_isUnramifiedAt` applies.
- `classFactor_eq_one_of_trivial`: applied to the idele `π_v` at a single place, triviality
  gives `χ_v(π_v) · (absNorm v)^{-s} = 1` (`HeckeEulerProduct.norm_uniformizerUnit`). This
  product is exactly the local factor `χ_v(π_v) q_v^{-s}` of the class factor, so every factor
  of the class factor is `1`.
- `mixedChar_mul_cpow_of_trivial`: a point `y` with `N y ≠ 0` is a unit of `V`
  (`Hecke.mul_inv_cancel_of_norm_ne_zero`). Apply `onIdeles_mul_cpow_eq`, whose conductor
  hypothesis holds by `conductor_eq_zero_of_trivial`, to `infiniteIdeleOf y`. Its divisor is `0`,
  and `classFactor χ 0 s = 1`.
- `trivial_iff`: the forward direction collects the three lemmas above. Conversely, conditions
  1 and 3 reduce `onIdeles_mul_cpow_eq` to `χ(x) ‖x‖^s = χV(x_∞) N(x_∞)^s`, which condition 2
  makes `1`, because `N(x_∞) > 0` (`norm_mixedInfiniteUnit_pos`).
