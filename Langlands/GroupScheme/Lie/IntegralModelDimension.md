# Lie dimension of smooth integral models

Module `Langlands.GroupScheme.Lie.IntegralModelDimension`.

Let `R` be a domain with fraction field `K` and `M` an integral model over `R` of an affine
group scheme `G` over `K`. Lie dimension is `Lie.dimension`, the dimension of the dual-number
identity kernel.

- `IntegralModel.lieDimension_baseChange_eq`: if `M` is smooth, then for any two fields `L`, `L'`
  with `R`-algebra structures, the base changes of `M.group` to `L` and to `L'` have the same Lie
  dimension. Each equals the rank of the relative Lie algebra of `M.group` at the corresponding
  point of `Spec R` (`Lie.dimension_baseChange_eq_rankAtStalk`); this rank is locally constant
  (`Lie.isLocallyConstant_lieRank`) and `Spec R` is connected because `R` is a domain.
- `IntegralModel.lieDimension_specialFibre_eq`: if moreover `R` is local, the special fibre of a
  smooth `M` has the Lie dimension of `G`. The special fibre is the base change to the residue
  field, and `G` has the Lie dimension of the base change to `K` through the generic
  isomorphism of `M` (`Lie.targetEquiv`).
- `GeneralLinear.lieDimension_groupScheme`: `GL_N` over a field `k` has Lie dimension `N ^ 2`,
  since its Lie kernel is linearly isomorphic to the `N × N` matrices over `k`
  (`DualNumber.pointKernelLinearEquiv`).

The two local instances record that the base changes and the special fibre of an integral
model of an affine group are affine.

These are standard facts (constancy of the fibre dimension of a smooth group scheme over a
connected base, and the dimension of `GL_N`), proved here from the Lie-rank results of
`Langlands.GroupScheme.Lie.SmoothFibreRanks`.
