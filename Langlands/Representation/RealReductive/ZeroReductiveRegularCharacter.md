# Regular character functions on `⁰G` for `G` and for `⁰G`

Module: `Langlands.Representation.RealReductive.ZeroReductiveRegularCharacter`.

Let `R : RealReductiveGroup 𝔸 G` be of inner type (`hR`) and `R₀ = R.zeroReductive hR` the real
reductive structure on `⁰G = R.zeroGroup`. A Hilbert representation `π` of `G` has regular
character functions (`IsRegularCharacterFunction`) in two senses:

- `Θ : ⁰G → ℂ` for `R`, a continuous character `χ` of the split component `A_G` and a Haar
  measure `μ` on `⁰G`;
- `Θ₀ : ⁰(⁰G) → ℂ` for `R₀`, the restriction `π.restrict R.zeroGroup`, a character `χ₀` of the
  split component of `R₀` and a Haar measure `μ₀` on `⁰(⁰G)`, which is all of `⁰G`.

The module proves that the two agree at every element `g ∈ ⁰G` that is regular for `R`.

## Main results

- `eq_of_isRegularCharacterFunction_zeroReductive`: under the hypotheses above,
  `Θ g = Θ₀ g` for every `g ∈ ⁰G` with `R.IsRegular g`.
- `zeroReductive_lieSplitComponent`: the split Lie component of `R₀` is `0`. For `Y` in it,
  `exp Y` lies in `⁰(⁰G) = ⁰G`, so `Y = 0` (`eq_zero_of_mem_lieSplitComponent_of_exp_mem`, using
  that `R₀` is of inner type).
- `locallyIntegrable_of_integrable_bump_mul`: on a Hausdorff, σ-compact, locally compact smooth
  manifold modelled on a finite-dimensional real space, with a Borel measure `ν`, a function `Ψ`
  such that `φ Ψ` is `ν`-integrable for every smooth compactly supported real `φ` is locally
  integrable. For a compact `K`, a smooth bump function equal to `1` on `K` and supported in a
  relatively compact neighbourhood shows that `Ψ` is integrable on `K`.

## Proof of `eq_of_isRegularCharacterFunction_zeroReductive`

1. *Haar measures.* Identify `⁰(⁰G)` with `⁰G` by `fullSliceEquiv`. The image `m` of `μ₀` is a
   Haar measure on `⁰G`, so `m = c • μ` with `c > 0` (`haarScalarFactor`). Put
   `D(x) = Θ₀(x)` on `⁰G`.
2. *Test functions.* Since the split component of `R₀` is trivial, a smooth compactly supported
   `f` on `⁰G` is a test function for `R₀` and any character of its split component
   (`mem_testFunction_of_fullSlice`). Its extension `F = R.extendTestFunction hR χ f` to `G` is a
   test function for `R` and `χ` and restricts to `f` on `⁰G`.
3. *The distributions agree.* For such `f`, `π(F)` defined with `μ` is a trace-class operator `T`
   with trace `∫ f Θ dμ`, and `π|⁰G(f)` defined with `μ₀` is a trace-class operator `T₀` with
   trace `∫ f Θ₀ dμ₀` (`hasTraceOn_restrict_iff`). Comparing the defining integrals gives
   `T₀ = c • T`, hence `c ∫ f Θ dμ = ∫ f Θ₀ dμ₀ = ∫ f D dm = c ∫ f D dμ`, and `∫ f Θ dμ =
   ∫ f D dμ`.
4. *Local integrability.* Both `Θ` and `D` are locally integrable for `μ`, by
   `locallyIntegrable_of_integrable_bump_mul` and the integrability clauses of the two regular
   character functions.
5. *Conclusion.* Two locally integrable functions with the same integrals against all smooth
   compactly supported functions agree almost everywhere (`ae_eq_of_integral_contMDiff_smul_eq`).
   Both are continuous on the open set of `R`-regular elements of `⁰G`; for `D` this uses that
   `R`-regular and `R₀`-regular elements of `⁰G` coincide (`isRegular_zeroReductive_iff`).
   A Haar measure charges every nonempty open set, so they agree on that open set
   (`Measure.eqOn_open_of_ae_eq`).
