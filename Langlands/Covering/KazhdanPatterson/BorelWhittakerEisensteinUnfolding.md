# The Whittaker coefficient of a convergent Borel Eisenstein series on a central cover

The module `Langlands.Covering.KazhdanPatterson.BorelWhittakerEisensteinUnfolding` proves
`borelWhittakerCoefficient_genuineEisensteinSeries`. For a nontrivial character `ψ` of
`𝔸_K / K`, the Whittaker coefficient of an absolutely convergent Borel Eisenstein series on a
central cover is the Jacquet integral of its section at the long Weyl element `w₀`:

    ∫_{N(K) \ N(𝔸_K)} E(n g) ψ̄(∑ᵢ n_{i,i+1}) dn = ∫_{N(𝔸_K)} f(σ(w₀)⁻¹ ñ(Y) g) ψ̄(∑ᵢ Y_{i,i+1}) dY.

This is the unfolding in Kazhdan and Patterson, *Metaplectic forms*, §II.2, printed p. 120.

## Hypotheses

The hypotheses are those of `borelConstantTerm_genuineEisensteinSeries` (module
`Langlands.Covering.GenuineBorelEisensteinUnfolding`):

- `K` is a number field with compact `𝔸_K / K`;
- the cover `p : E → GL_r(𝔸_K)` has continuous multiplication and compact neighbourhoods;
- its kernel is central and killed by a positive integer `n`;
- there is a rational lift `s` and a unipotent lift family `U`;
- `l : N(𝔸_K) → E` is a continuous lift over the inclusion, compatible with the block lifts of `U`
  and equal to `s` on `N(K)`;
- `f` is a continuous section, left invariant under `s` of the rational Borel subgroup and under
  the lifted adelic block radicals;
- `f` has summable majorants uniform on compact sets (`HasSummableBorelMajorants`);
- `μ` is a covolume-one Haar measure on `𝔸_K`.

To these the theorem adds a continuous character `ψ` of `𝔸_K` that is trivial on `K` and not
trivial. The conclusion is

    borelWhittakerCoefficient U ψ (genuineEisensteinSeries s (BlockShape.singletons r) f) g
      = ∫ Y, borelIntertwiningIntegrand U Fin.revPerm f g Y · ψ(-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) dμ^Y.

The integrability of the right-hand integrand is part 1 of
`borelConstantTerm_genuineEisensteinSeries` at `w = Fin.revPerm`, since the twist has norm one.

## Matrix lemmas

- `simpleRootEntrySum_borelMatrixUpperUnipotent`: the upper unitriangular matrix with the strictly
  upper entries of `X` has the same first-superdiagonal sum as `X`.
- `weylMinusPatternEquiv_symm_val`: the minus-pattern matrix of `w⁻¹` with coordinates `Y` is that
  upper unitriangular matrix for `X = weylInversionMatrix w Y`.

## Restated helpers

The private declarations below repeat private declarations of
`Langlands.Covering.GenuineBorelEisensteinUnfolding` with the same names and proofs:

- `borelPatternBruhatCosets`, which indexes `B(K) \ GL_r(K)` by pairs of a permutation `w` and a
  rational point of the minus group of `w⁻¹`;
- `borelWeylSection_term_eq` and `continuous_borelWeylSection`;
- `borelWeylSection_plus_invariant`: the Weyl section `S g w` is left invariant under the adelic
  plus group of `w⁻¹`;
- `continuous_genuineEisensteinSeries_of_majorant`;
- `borelWeylSection_periodization`: on the fundamental domain `D` of `N(K)`, `E(l(x) g)` is the
  finite sum over `w` of the periodizations of `S g w` over the rational minus group of `w⁻¹`,
  and each periodization of `‖S g w‖` has finite integral over `D`.

`borelWeylSection_twisted_coordinate_integral` adapts the private
`borelWeylSection_coordinate_integral`. It rewrites the minus integral of
`S g w · simpleRootTwist ψ` in the inversion-entry coordinates `Y` of `N_w(𝔸_K)`. The coordinate
change preserves the measure. On the coordinates the Weyl section is
`borelIntertwiningIntegrand U w f g Y` (`borelIntertwiningIntegrand_eq_compatible`). The twist is
`ψ(-simpleRootEntrySum (weylInversionMatrix w Y))` by the two matrix lemmas.

## The proof

1. `borelWhittakerCoefficient_eq_patternIntegral` (module
   `Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison`) writes the Whittaker
   coefficient as `∫_D E(l(x) g) ψ̄(∑ᵢ x_{i,i+1}) dν(x)`. The Eisenstein series is continuous by
   the majorants. It is left invariant under `s(N(K))` (`genuineEisensteinSeries_rational_mul`).
2. Let `T_w(x) = S g w (x) · simpleRootTwist ψ x`. The twist is multiplicative and trivial on
   rational points. So the integrand on `D` is `∑_w ∑_{q} T_w(q x)`, with `q` in the rational
   minus group of `w⁻¹`. Each periodization has finite absolute integral, since the twist has
   norm one. The integral of the finite sum is the sum of the integrals.
3. `T_w(h x) = simpleRootTwist ψ h · T_w(x)` for `h` in the adelic plus group of `w⁻¹`, by plus
   invariance of `S g w` and multiplicativity of the twist. `borelWeylUnfolding_twisted` (module
   `Langlands.Covering.KazhdanPatterson.BorelWhittakerWeylUnfolding`) turns the `w` term into
   `(∫_{D_H} simpleRootTwist ψ) · ∫_{N_w(𝔸_K)} T_w`.
4. For `w ≠ Fin.revPerm`, also `w⁻¹ ≠ Fin.revPerm`. So the plus pattern of `w⁻¹` contains a pair
   `(i, i + 1)` (`exists_simpleRoot_weylPlusPattern`), and the first factor vanishes
   (`setIntegral_simpleRootTwist_weylPlus_eq_zero`). For `w = Fin.revPerm`, the reversal reverses
   every pair, so its plus pattern is empty. The first factor is `1`
   (`setIntegral_simpleRootTwist_weylPlus_eq_one`).
5. The remaining minus integral for `w₀` is the stated coordinate integral, by
   `borelWeylSection_twisted_coordinate_integral`.
