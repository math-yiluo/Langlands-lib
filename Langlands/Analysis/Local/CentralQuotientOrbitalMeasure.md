# Haar measure and integration on the quotient by a central subgroup

The module `Langlands.Analysis.Local.CentralQuotientOrbitalMeasure` compares two ways of
integrating over the quotient of a topological group `G` by a normal subgroup `Z`: on the right
cosets `LeftQuotient Z = Z \ G`, where the Weil quotient measures of the Library live
(`IsCompatible`, module `Langlands.Analysis.Local.QuotientMeasure`), and on the
quotient group `G ⧸ Z`. The homeomorphism between them is `quotientInversion Z`
(module `Langlands.Group.LeftQuotientInversion`), induced by `g ↦ g⁻¹`.

Throughout, `G` is a topological group, `Z` is a normal subgroup, and `Z`, `Z \ G` and `G ⧸ Z`
carry their Borel σ-algebras.

## Haar measure on the quotient group

`IsCompatible.isHaarMeasure_map_quotientInversion`: if `ν` on `Z \ G` is compatible with `μ` on
`G` and a right-invariant measure `η` on `Z`, then the image of `ν` under `quotientInversion Z` is
a left Haar measure on `G ⧸ Z`.

Compatibility makes `ν` regular, positive on nonempty open sets and invariant under the right
translations of `Z \ G`. Inversion turns right translation by `x⁻¹` on the cosets into left
multiplication by the class of `x` on the quotient group, so the image measure is
left-invariant. Finiteness on compact sets and positivity on open sets are transported along the
homeomorphism.

## Integrals in the two conventions

`integral_descend_eq_integral_map_quotientInversion`: let `ν` be any measure on `Z \ G`, let
`F : G → ℂ` be invariant under left
multiplication by `Z`, with descent `descend Z F` to `Z \ G`, and let `f : G ⧸ Z → ℂ` satisfy
`f([g]) = F(g)`. If the image measure of `ν` on `G ⧸ Z` is inversion invariant, then
`∫ descend Z F dν = ∫ f d(image of ν)`.

On the class of `g` the descended function is `F(g) = f([g⁻¹]⁻¹)`. The integral is transported
along the homeomorphism, and inversion invariance of the image measure removes the inverse.
