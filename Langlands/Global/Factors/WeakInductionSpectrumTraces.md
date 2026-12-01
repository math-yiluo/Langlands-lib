# First power traces of a weak induction of a Hecke character

Module `Langlands.Global.Factors.WeakInductionSpectrumTraces`, namespace
`Langlands.Global.WeakInductionTraces`. Let `E'/E` be an extension of number fields, `χ` a
Hecke character of `E'`, and `t` a spectral system of rank `n` over `E` weakly induced from `χ`
(`SpectralSystem.IsWeakInductionOf`). At the places `v` given by that relation, the Euler
polynomial of `t` is the induced one:

`∏_i (1 - z_i X) = ∏_{w | v} (1 - χ_w(ϖ_w) X^(f(w|v)))`.

Here the `z_i` are the eigenvalues of `t` at `v` and `f(w|v)` is the inertia degree. The module
reads off the first power traces of `t` at `v` from this identity.

## Polynomial lemmas

- `coeff_prod_of_coeff_zero`: a product of polynomials with constant coefficient `1` has
  constant coefficient `1`, and its coefficient of `X` is the sum of those of the factors.
- `sum_eq_of_prod_eq`: if `∏_i (1 - z_i X) = ∏_w (1 - a_w X^(f_w))` with all `f_w ≥ 1`, then
  `∑_i z_i = ∑_{f_w = 1} a_w`, by comparing the coefficients of `X`.
- `norm_eq_of_prod_eq`: if moreover `|a_w| = r^(f_w)` with `r > 0`, every `z_i` has absolute
  value `r`. Evaluating at `z_i⁻¹` gives `z_i^(f_w) = a_w` for some `w`.
- `sum_inv_eq_of_prod_eq`: under the same hypotheses, `∑_i z_i⁻¹ = ∑_{f_w = 1} a_w⁻¹`. For
  `|x| = r` one has `x⁻¹ = conj(x) / r²`, so this is the conjugate of `sum_eq_of_prod_eq`
  divided by `r²`.
- `norm_sum_pow_mul_le`: if all `|z_i| = r > 0`, then
  `|∑_i z_i^k| |∑_i z_i^(-k)| ≤ n r^k · n r^(-k) = n²`.

## Weak inductions

- `inertiaDeg_pos`: inertia degrees are positive.
- `exists_norm_finiteUniformizerValue`: there is a real `β` with
  `|χ_w(ϖ_w)| = (N v^(-β))^(f(w|v))` for every finite place `v` of `E` and every `w | v`. It is
  `CuspidalSatakeBound.exists_norm_finiteUniformizerValue` (`|χ_w(ϖ_w)| = q_w^(-β)`), together
  with `q_w = N v^(f(w|v))` (`Ideal.absNorm_pow_inertiaDeg`).
- `exists_traces`: there is a finite set `S₁` of places of `E` such that, for `v ∉ S₁` outside
  the exceptional set of `t`,
  - `tr(A_v) = ∑_{w | v, f(w|v) = 1} χ_w(ϖ_w)`,
  - `tr(A_v⁻¹) = ∑_{w | v, f(w|v) = 1} χ_w(ϖ_w)⁻¹`,
  - `|tr(A_v^k)| |tr(A_v^(-k))| ≤ n²` for every `k`.

  The set `S₁` consists of the places where the weak-induction relation does not hold. The proof
  writes the Euler polynomial at `v` with the canonical uniformizers
  (`isUniformizerFamily_canonicalUniformizers`). It then applies the polynomial lemmas with
  `a_w = χ_w(ϖ_w)`, `f_w = f(w|v)` and `r = N v^(-β)`.

## Mathematical origin

These are elementary consequences of the shape of the Euler factor of an induced representation,
`L_v(s, Ind χ) = ∏_{w | v} L_w(s, χ_w)`, with `q_w = q_v^(f(w|v))`. The module proves only the
consequences used by `Langlands.Global.WeakInductionPairLog.weakInductionTwistedPairLogLimit`.
