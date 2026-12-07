# The completed L-function of a power of the idele norm at `s = 1`

The module `Langlands.Global.Factors.HeckeCompletedLFunctionNormPower` proves
`HeckeCharacter.IsCompletedLFunction.exists_pos_eq_of_eq_full_pow`. Let `χ` be a Hecke character
with `χ(x) = ‖x‖^k` for every idele `x`, with `k ≥ 1`, and let `Λ` be a completed L-function of `χ`
(`HeckeCharacter.IsCompletedLFunction`). Then there are a function `G`, holomorphic at `1`, and a
real number `b > 0` with `G 1 = b` and `Λ s = G s` for every `s` near `1` at which `Λ` is
holomorphic. So `Λ s → b` as `s → 1` through those points. In Tate's normalization `Λ` is
`s ↦ ξ_K(s + k)`, and `b` is the completed Dedekind zeta function at `1 + k`.

`IsCompletedLFunction` fixes `Λ` only as a meromorphic function, so the statement compares `Λ`
with `G` only where `Λ` is holomorphic.

## Auxiliary results

- `eq_of_forall_ofReal_cpow_eq`: if `t^e = t^f` for every real `t > 0`, then `e = f`. With
  `s = 1/(‖e - f‖ + 1)` and `t = exp(s)`, `exp(s(e - f)) = 1`, so `s(e - f)` is an integer
  multiple of `2πi` of norm less than `1`, hence `0`.
- `Gammaℝ_ofReal_eq` and `Gammaℂ_ofReal_eq`: at a real `x > 0`, `Γ_ℝ(x) = π^{-x/2} Γ(x/2)` and
  `Γ_ℂ(x) = 2 (2π)^{-x} Γ(x)` are positive real numbers.
- `exponent_eq_of_isRealCharacterPresentation` and `exponent_eq_of_isComplexCharacterPresentation`:
  a presentation (`IsRealCharacterPresentation`, `IsComplexCharacterPresentation`) of the
  archimedean component of `‖·‖^k` has exponent `k`. At a positive real `t`, the presented
  character is `t^e` at a real place and `t^{2e}` at a complex place. The component of the norm is
  `t` at a real place and `t^2` at a complex place, because the ring isomorphisms of the
  completions with `ℝ` and `ℂ` are isometries. So `t^e = t^k`, respectively `t^{2e} = t^{2k}`.
- `exists_pos_prod_ofReal`: a finite product of positive reals is a positive real.

## The proof of the main theorem

Write `D(s)` for the product of the denominators of the archimedean factors of the presentations
supplied by `IsCompletedLFunction`, and `Q(s) = ∏_v (1 - χ_v(ϖ_v) N(v)^{-s})` for the reciprocal
Euler product (`HeckeEulerProduct.inverseEulerProduct`). Since `‖χ_v(ϖ_v)‖ = N(v)^{-k}`
(`norm_finiteComponent_uniformizer_of_norm_onIdeles`), `Q` is holomorphic and nonzero on
`1 < k + Re s`, which contains `s = 1`.

1. **The identity `Λ D Q = 1`.** On `1 < k + Re s`, `Λ(s) D(s) Q(s) = 1` wherever `Λ` is
   holomorphic. The argument is that of `IsCompletedLFunction.exists_mul_mul_eq_one`, repeated
   here with the explicit `D`. Far to the right the Euler product identity of `IsCompletedLFunction`
   and the convergence of the Euler product to `Q⁻¹` (`hasProd_lFactor`) give the identity. The
   meromorphic function `Λ D Q - 1` vanishes on an open set of the connected half-plane, so it has
   infinite order everywhere there, and it vanishes at the points where `Λ` is holomorphic.
2. **`D(1) > 0`.** The real factors are `Γ_ℝ(1 + k + ε)⁻¹`, with `ε` the parity of the
   presentation, and the complex factors are `Γ_ℂ(1 + k + |w|/2)⁻¹`, with `w` the weight, since the
   exponents are `k`. All are positive reals.
3. **`Q(1) > 0`.** Each factor `1 - χ_v(ϖ_v) N(v)^{-1}` is `1 - N(v)^{-k-1}` or `1`, a real number
   in `[0, 1]`. The partial products are nonnegative reals, so their limit `Q(1)` is a nonnegative
   real, and it is nonzero.
4. `G(s) = (D(s) Q(s))⁻¹` is holomorphic at `1` with `G(1) = (D(1) Q(1))⁻¹ > 0`, and `Λ = G` near
   `1` wherever `Λ` is holomorphic, by step 1.

## Sources

J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979), §3: the local
and global L-factors of Hecke characters. The normalizations are those of
`HeckeGlobalFunctionalEquationStatement` and `HeckeCharacter.IsCompletedLFunction`.
