# Harmonic forms on `𝔭` with regular coefficients for `SU(p, n - p)`

This module derives `SpecialUnitaryRegularHarmonicStatement` from Weyl's unitary trick
`SpecialLinearUnitaryTrickStatement` (`specialUnitaryRegularHarmonic_of_unitaryTrick`). The work
is done in `eq_zero_of_specialUnitaryHarmonic`, which proves the conclusion for a representation
on an inner product space on which `𝔰𝔲(n)` acts by skew-adjoint operators. All declarations are
in namespace `Langlands.Archimedean`. The definitions `specialUnitaryCompactLie`,
`specialUnitaryUpperBlock`, `specialUnitaryLowerBlock` and `slMatrixUnit` are those used by the
statement.

## Mathematical outline

Let `A = {a | a < p}`. A form `f` as in the statement is determined by its values on tuples of
projected matrix units `slMatrixUnit n a b`. If a tuple contains a pair `(a, b)` with both
indices in the same block, its projected matrix unit lies in `𝔨` and the evaluation is zero.
For a tuple of cross-block pairs, the arguments are matrix units in the upper right block `𝔭⁺`
(`a ∈ A`, `b ∉ A`) or in the lower left block `𝔭⁻` (`a ∉ A`, `b ∈ A`). Let `r` and `t` count
them, so `r + t = i`. Extend `σ` to a regular weight family `e` of highest weight `l` on `𝔤𝔩_n`
using `exists_isRegularWeightFamily`. The value then lies in both of the following subspaces.

- `isoSum A e l r`, by the closedness of `f` for `∂` and `∂^♮` (the `𝔭⁺` analysis,
  `IsRegularWeightFamily.mem_isoSum_of_alternating` for `A` with the projection
  `specialUnitaryUpperBlock`).
- `isoSum Aᶜ e l t`, by the closedness for `∂̄` and `∂̄^♮` (the result for `Aᶜ` with the
  projection `specialUnitaryLowerBlock`).

The spans in the coefficient space of the values of harmonic `r`-forms on `𝔭⁺` and harmonic
`t`-forms on `𝔭⁻` lie in these respective isotypic sums by
`IsRegularWeightFamily.mem_isoSum_of_harmonic`. This is the restriction on coefficient values
from the extremal-weight argument in the proof of Kostant's theorem (Knapp–Vogan,
*Cohomological Induction and Unitary Representations*, 1995, Lemma 4.140 and the proof of
Theorem 4.139, printed pp. 308–309). For regular highest weight the two sums are orthogonal
whenever `r + t ≠ |A| |Aᶜ|`, as shown in `IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl`.
Since `|A| |Aᶜ| = p (n - p)`, the hypothesis `i ≠ p (n - p)` forces every matrix-unit
evaluation to vanish, and multilinearity gives `f = 0`.

## The blocks of `𝔰𝔲(p, n - p)`

- `upperIndexBlock n p = {a : Fin n | a < p}`. Membership is given by `mem_upperIndexBlock`
  and `mem_compl_upperIndexBlock`. For `p ≤ n` the cardinalities are `p` and `n - p` by
  `card_upperIndexBlock` and `card_compl_upperIndexBlock`.
- `slMatrixUnit_mem_specialUnitaryCompactLie`: the projected matrix unit `slMatrixUnit n a b`
  with `a`, `b` in the same block commutes with the signature matrix `diag(1_p, -1_{n-p})`, so it
  lies in `𝔨 = specialUnitaryCompactLie n p`.
- `specialUnitaryUpperBlock_slMatrixUnit`: for `a`, `b` in different blocks, the projection onto
  the upper right block maps `E_{ab}` to itself if `a < p ≤ b` and to `0` otherwise.
- `specialUnitaryLowerBlock_slMatrixUnit`: the same for the lower left block and `Aᶜ`.

## Alternating forms on the matrix units

`AlternatingMap.eq_zero_of_apply_slMatrixUnit`: an alternating form on `𝔰𝔩_n(ℂ)` that vanishes
on every tuple of projected matrix units `slMatrixUnit n a b` is zero. Every `X ∈ 𝔰𝔩_n(ℂ)` is
`∑ X_{ab} slMatrixUnit n a b` (`eq_sum_smul_slMatrixUnit`). The proof expands by multilinearity.

## Concentration in degree `p (n - p)`

- In `eq_zero_of_specialUnitaryHarmonic` take `p ≤ n`. Let `W` be a finite-dimensional complex inner product
  space and `σ` an irreducible representation of `𝔰𝔩_n(ℂ)` on `W` of regular highest weight, on
  which every skew-Hermitian `X` acts skew-adjointly. Let `i ≠ p (n - p)`, and let `f` be an
  alternating `i`-form satisfying the five hypotheses of `SpecialUnitaryRegularHarmonicStatement`
  (vanishing on `𝔨`, closed for `∂`, `∂̄` and the two contractions). Then `f = 0`. The proof
  follows the outline above. The contraction conditions of the statement are rewritten for
  `A` and for `Aᶜ`, exchanging the two summation indices for the latter.
- `specialUnitaryRegularHarmonic_of_unitaryTrick` (**reduction to Weyl's unitary trick**):
  `SpecialLinearUnitaryTrickStatement → SpecialUnitaryRegularHarmonicStatement`. The unitary
  trick gives an inner product (`InnerProductSpace.Core`) on `F` for which `𝔰𝔲(n)` acts
  skew-adjointly. With the normed group and inner product space structures it defines,
  `eq_zero_of_specialUnitaryHarmonic` applies.
