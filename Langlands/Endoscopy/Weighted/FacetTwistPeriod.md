# Periodicity of a twisted Frobenius on a group

This module proves a lemma of pure group theory, in the namespace
`Langlands.Endoscopy.Weighted.Facet.TwistPeriod`. It is used to show that the twisted Frobenius
of a geometric cyclic grading has finite order relative to the Frobenius, which makes the
twisting cocycle continuous.

## Setting

`P` is a group and `Fr, ϑ ∈ MulAut P`; `MulAut.conj h` is conjugation by `h`.

- `mul_conj_mul_inv`: `f * conj h * f⁻¹ = conj (f h)`.
- `fixedPoints f` is the subgroup of points fixed by `f`. `fixed_pow_mul` and
  `apply_mem_fixedPoints` record that fixed points of `f ^ m` are fixed by `f ^ (m * k)`, and
  that an automorphism commuting with `f` preserves them.

## The lemma

`exists_pow_eq_pow` assumes:
- `ϑ` has finite order;
- `Fr * ϑ * Fr⁻¹ = ϑ * conj z`;
- every element of `P` is fixed by a positive power of `Fr`;
- every positive power of `Fr` has finitely many fixed points.

It concludes that `(ϑ * conj c * Fr) ^ n = Fr ^ n` for some `n > 0`.

Proof, as implemented:

1. Choose `M₀ > 0` with `Fr ^ M₀` fixing `c` and `z`. By induction on `i`,
   `Fr ^ i * ϑ * (Fr ^ i)⁻¹ = ϑ * conj h_i` with `h_i` fixed by `Fr ^ M₀`. These elements lie in
   the finite set `ϑ * conj (fixed points of Fr ^ M₀)`. By pigeonhole
   (`Set.Finite.exists_lt_map_eq_of_forall_mem`) two of them agree, so some `Fr ^ D` with
   `D > 0` commutes with `ϑ`.
2. For `M = M₀ * D`, `Fr ^ M` commutes with `ϑ` and fixes `c` and `z`. Let `F` be the fixed
   subgroup of `Fr ^ M`. The set `𝒢 = {ϑ ^ i * conj h | i ∈ ℤ, h ∈ F}` is a subgroup, because `ϑ`
   preserves `F`. It is finite, since it lies in the image of the finite set
   `zpowers ϑ × F`.
3. Conjugation by `Fr` maps `𝒢` into itself, by `Fr * ϑ * Fr⁻¹ = ϑ * conj z` and
   `mul_conj_mul_inv`. So by induction `T ^ i * (Fr ^ i)⁻¹ ∈ 𝒢` for `T = ϑ * conj c * Fr`.
4. `T ^ M * (Fr ^ M)⁻¹` lies in the finite group `𝒢`, so it has some positive order `j`. Since
   `Fr ^ M` commutes with `T`, `T ^ (M * j) = Fr ^ (M * j)`.
