# Word derivatives on `U(r)`, uniformly in the parameter

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). It is the analogue, uniform in the parameter `s` of
`kpComplexCharacterFamily k s` on a ball, of the Library's
`NormalizedIntertwining.Archimedean.CompactWords.exists_compactWordBound`, and its proof follows
the same induction.

## Derivatives along `U(r)`

- `rightDerivative_eqOn_unitary`: if smooth `f` and `g` agree on `U(r)` and `X` is skew-Hermitian,
  then `R(X) f` and `R(X) g` agree on `U(r)`, because `κ exp(tX)` stays in `U(r)` (Library
  `rightDerivative_eq_deriv` and `expCurve_mem_unitaryCompact`).
- `iteratedRightDerivative_eqOn_unitary`: the same for words of skew-Hermitian matrices. For a
  flat family `F`, the derivatives `R(D) F_s` along such words therefore agree on `U(r)` for all
  `s`.

## The first-order bound

`norm_charDeriv_le` bounds `charDeriv k s U` by `∑_i |U_ii| (2(‖s‖ + |(r-1)/2 - i|) + |k_i|)`.

`exists_first_order_bound_uniform`: for a matrix `X` and `R` there is `C ≥ 0` such that for all `s`
with `‖s‖ ≤ R`, all `h` in the principal series of `kpComplexCharacterFamily k s` and all
`κ ∈ U(r)`,

`|R(X) h(κ)| ≤ C (|h(κ)| + ∑_a |R(E_a) h(κ)|)`,

where `E_a = compactDirection ℂ r a` is a basis of the skew-Hermitian matrices. Proof: with
`Z = κ X κᴴ`, write `κ X = upper(Z) κ + κ W` with `W = κᴴ skew(Z) κ` skew-Hermitian (Library
`upperPart_add_skewPart`). The first term contributes `charDeriv k s (upper Z) · h(κ)` by
`fderiv_upper_mul_eq`, and the second `∑_a coord_a(W) R(E_a) h(κ)`. The coefficients are
continuous in `κ` and bounded on the compact `U(r)`, uniformly for `‖s‖ ≤ R`.

## Words

`exists_compactWordBound_uniform`: for a word `Xs` of matrices and `R` there are a finite set `S`
of words of skew-Hermitian matrices, containing the empty word, and `C ≥ 0` such that for all `s`
with `‖s‖ ≤ R`, all `h` in the principal series of `kpComplexCharacterFamily k s` and all `B`: if
`|R(D) h| ≤ B` on `U(r)` for every `D ∈ S`, then `|R(Xs) h| ≤ C B` on `U(r)`.

Proof by induction on the length. For `X :: Xs` apply the first-order bound to `R(Xs) h`, and move
each `R(E_a)` past `R(Xs)` with the Library commutation formula
`iteratedRightDerivative_cons_eq`. This produces `R(Xs)(R(E_a) h)` and words of the same length
as `Xs`, with one letter replaced by a commutator, to which the induction hypothesis applies.
