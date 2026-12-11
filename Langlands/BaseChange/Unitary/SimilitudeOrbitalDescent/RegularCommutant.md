# Matrices commuting with a regular standard Levi element

Let `C` be a similitude model over a field `F` of characteristic zero, with matrix algebra
`R = ∏_w M_n(B_w)`, and `P` a standard Levi shape. A similitude `γ` is regular semisimple
(`C.IsRegularSemisimple γ`) when each component `γ_w ∈ GL_n(B_w)` is regular semisimple.
This module proves that the centralizer of a regular semisimple element of the standard Levi
lies in the Levi, and deduces that the relative discriminant `C.relativeDiscriminantAbs P γ`
does not vanish.

## Block-diagonal commutants

- `GeneralLinear.BlockShape.offBlock_eq_zero_of_mem_leviSubgroup`: an element of the block
  Levi subgroup of `GL_n(K)` has zero entries outside the diagonal blocks.
- `SimilitudeModel.offBlock_eq_zero_of_commute`: let `γ` be a regular semisimple element of
  the standard Levi and `Y ∈ M_n(B_w)` a matrix commuting with `γ_w`. Then the entries of
  `Y` outside the diagonal blocks of `P` at `w` vanish. Since `B_w` is infinite, there is
  `s ∈ B_w` with `det(s + Y) ≠ 0`, that is, `s` is not a root of the characteristic polynomial
  of `-Y`. The invertible matrix `s + Y` commutes with `γ_w`, which is a regular element of
  the block Levi of `GL_n(B_w)`, so it lies in that Levi
  (`Langlands.BaseChange.mem_leviSubgroup_of_commute_regular`); its off-block entries,
  which are those of `Y`, vanish.
- `mem_standardLevi_of_commute`: a similitude commuting with a regular semisimple element
  `γ` of the standard Levi lies in the standard Levi.
- `map_twistedCentralizer_eq`: for such `γ`, the centralizer of `γ` in the standard Levi,
  mapped into the similitude group, is the centralizer of `γ` in the similitude group. These
  are the untwisted centralizers `TraceFormula.twistedCentralizer` for the identity
  automorphism.

## Nondegeneracy of the relative discriminant

Write `V_k = skewLayer P k` for the skew-adjoint matrices supported on the blocks at distance
`k + 1` above the diagonal, and `layerConj P x k` for conjugation by a standard Levi element
`x` on `V_k`.

- `eq_zero_of_commute_of_mem_layerBlocks`: a matrix supported on the layer at distance
  `k + 1` that commutes with a regular semisimple standard Levi element is zero. Entries
  outside the diagonal blocks vanish by `offBlock_eq_zero_of_commute`, and entries inside a
  diagonal block lie outside the layer.
- `det_id_sub_layerConj_ne_zero`: for regular semisimple `x`, the map `1 - Ad(x⁻¹)` on `V_k`
  has trivial kernel, hence nonzero determinant. A fixed vector `Y` of `Ad(x⁻¹)` commutes
  with `x`, so it is zero by the previous item.
- `det_layerConj_ne_zero`: `Ad(x)` on `V_k` has inverse `Ad(x⁻¹)`.
- `det_discOperator_ne_zero`: if `R` is finite-dimensional over `F` and some coefficient is
  not fixed by the conjugation, the operator `C.discOperator P x` defining the relative
  discriminant has nonzero determinant: by `det_discOperator` of the module
  `Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.DiscriminantFactorization`, this
  determinant is `±∏_k det(Ad(x) | V_k)² det(1 - Ad(x⁻¹) | V_k)⁴`.
- `relativeDiscriminantAbs_pos`: over a nonarchimedean local field, under the same
  hypotheses, `0 < C.relativeDiscriminantAbs P x`, because the relative discriminant is the
  square root of the normalized absolute value of that determinant.

## The rank-two hypothesis

When the coefficient algebra `M` has rank `2` over `F` (with the `F`-algebra structure given
by `C.scalar`), as for an unramified similitude datum (`UnramifiedSimilitudeDatum.quadratic`),
the two hypotheses above hold:

- `exists_coefficientConjugation_ne`: some coefficient is not fixed by the conjugation.
  Otherwise every coefficient is a scalar by the axiom `fixedCoefficients`, so `M` would be
  spanned by `1` and have rank at most `1`.
- `finiteDimensional_matrixAlgebra`: `R` is finite-dimensional over `F`, being `F`-linearly
  isomorphic to `n × n` matrices over `M` by collecting the components of each entry.
