# Centralizers in a cocompact discrete subgroup

Let `H` be a locally compact Hausdorff topological group, `Γ` a discrete
subgroup with compact quotient `Γ \ H`, and `γ₀` an element of `Γ`. Write `C`
for the centralizer of `γ₀`, in the form `twistedCentralizer (MonoidHom.id H) γ₀`
used for orbital integrals.

- `exists_isCompact_centralizer_cover`: there is a compact set `K` such that
  every `c ∈ C` is `g * y` with `g ∈ Γ ∩ C` and `y ∈ K`.
- `compactSpace_leftQuotient_centralizer`: the quotient `(Γ ∩ C) \ C` is
  compact.
- `measure_univ_ne_top_of_cocompact_centralizer`: every regular measure on this
  quotient has finite total mass. This applies to the quotient measures of
  `IsCompatible`, which are regular.

## Proof

By `exists_isCompact_mul_eq_univ` there is a compact `Ω` with `Γ Ω = H`. The
set of conjugates `k γ₀ k⁻¹`, `k ∈ Ω`, is compact, so it meets the closed
discrete subgroup `Γ` in a finite set `T`. For each `t ∈ T` of the form
`γ⁻¹ γ₀ γ` with `γ ∈ Γ`, choose one such `γ_t`. Let `K` be the union of the
translates `γ_t Ω`.

For `c = γ k ∈ C` with `γ ∈ Γ` and `k ∈ Ω`, the relation `c⁻¹ γ₀ c = γ₀` gives
`γ⁻¹ γ₀ γ = k γ₀ k⁻¹`, an element `t` of `T`. Then `g = γ γ_t⁻¹` lies in `Γ`
and centralizes `γ₀`, and `g⁻¹ c = γ_t k` lies in `K`.

The centralizer is closed, so the part of `K` in `C` is compact in `C`, and its
image is the whole quotient.

This is the standard argument that the centralizer of a rational element has
finite covolume when the ambient adelic quotient is compact, as for the unit
group of a division algebra.
