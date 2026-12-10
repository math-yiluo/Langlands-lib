# Matrix traces on the factors of a commutant and of a twisted fixed algebra

Let `E / F` be cyclic of degree `l` with generator `σ`, `F` of characteristic zero, let
`δ ∈ GL_n(E)` have cyclic norm conjugate by `a` to a semisimple `x ∈ GL_n(F)`, and let `eA`
identify the commutant of `x` with `∏ᵢ M_{dᵢ}(Kᵢ)`. The twisted fixed algebra `T` of `δ` is the
product of its factors `Bᵢ` paired with the factors of the commutant through the centres (module
`CyclicFixedAlgebraFactors`).

## Main declarations

- `pairedFactorRingEquiv_symm_single_algebraMap`: the scalar `k ∈ Kᵢ` in the paired factor `i` is
  the central element of `T` paired with the scalar `k` in the factor `i` of `∏ᵢ M_{dᵢ}(Kᵢ)`.
- `trace_center_eq`: a central element of `T` and the central element of the commutant of `x`
  paired with it have the same matrix trace.
- `commutantTrace`, `commutantFactorTrace`: the matrix trace of `M_n(F)` on the commutant of `x`
  and on its factor `i`.
- `twistedFixedTrace`, `twistedFactorTrace`: the functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` of `M_n(E)` on
  `T` and on its factor `Bᵢ`.
- `commutantFactorTrace_mul_comm`, `twistedFactorTrace_mul_comm`, `twistedFixedTrace_mul_comm`:
  these functionals vanish on commutators.
- `commutantFactorTrace_algebraMap`: the two factor functionals agree on the centre `Kᵢ`.
- `commutantFactorConstant`: the constant `cᵢ ∈ Kᵢ` with `tr = Tr_{Kᵢ/F}(cᵢ · Trd)` on the factor
  `i` of the commutant.
- `commutantFactorTrace_eq`, `commutantTrace_eq_sum`: the matrix trace on the commutant is
  `∑ᵢ Tr_{Kᵢ/F}(cᵢ · Trd Xᵢ)`.
- `twistedFactorTrace_eq`, `twistedFixedTrace_eq_sum`: `[E:F]⁻¹ Tr_{E/F} ∘ tr` on `T` is
  `∑ᵢ Tr_{Kᵢ/F}(cᵢ · Trd Yᵢ)`, with the same constants.
- `commutantFactorConstant_ne_zero`: `cᵢ ≠ 0`.

## Proofs

`trace_center_eq`: the identification of centres is the restriction of the scalar extension
isomorphism `E ⊗ T ≅ E ⊗ C_x`, which is conjugation by `a` on matrices; conjugate matrices have the
same trace, and for an element of `M_n(F) ⊂ M_n(E)` the functional `[E:F]⁻¹ Tr_{E/F} ∘ tr` is the
matrix trace. Both factor functionals vanish on commutators and agree on `Kᵢ`, so the trace descent
`eq_trace_mul_reducedTrace` (module `CentralSimpleTraceFunctional`) writes them as
`Tr_{Kᵢ/F}(c · Trd)`; the constant depends only on the restriction to `Kᵢ` and the reduced degree
`dᵢ` (`traceFunctionalConstant_congr`), so it is the same `cᵢ` on both sides. Finally `cᵢ ≠ 0`
because `tr(eA⁻¹(1ᵢ)) = Tr_{Kᵢ/F}(cᵢ · dᵢ)`, and the trace of an idempotent matrix vanishes in
characteristic zero only for the zero matrix (`LinearMap.IsIdempotentElem.trace_eq_zero_iff`), while
`eA⁻¹(1ᵢ) ≠ 0`.

## Origin

The normalization of Haar measures on inner forms by reduced-trace forms, compatible with the
matrix trace form on `M_n`, as in the comparison of orbital integrals of J. Arthur and L. Clozel,
*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §3.
