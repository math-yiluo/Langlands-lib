# Endomorphisms of the end trait commuting with arithmetic automorphisms

Let `νs`, `νK`, `νΩ`, `τ` be compatible endomorphisms of the following rings:

- the strict ring,
- its fraction field (the maximal unramified subextension),
- the separable generic closure,
- the strict residue ring.

Let `σ`, `σ'` be elements of `Gal(endGenericClosure k / endField k)` with
`σ' ∘ νΩ = νΩ ∘ σ` as ring maps (ordinary composition of ring
homomorphisms). This is the hypothesis on `σ`, `σ'` in `IsChartTraitTransport`
(module `Langlands.Correspondence.Laumon.LocalFourierBaseChange`).

## Rings

- `unramifiedGalois_comp_comm`: the restrictions of `σ`, `σ'` to the maximal
  unramified subextension satisfy `σ' ∘ νK = νK ∘ σ`. Embed into the separable
  generic closure and use `hΩ`.
- `strictRingGalois_comp_comm`: the same relation for `νs` on the strict ring.
  Restrict the previous relation along `hK`.
- `strictResidueGalois_comp_comm`: the same relation for `τ` on the strict
  residue ring. Use the surjectivity of the residue map and `hτ`.

## Schemes

Scheme equations below are written in diagram order (`≫`). Since `Spec` is
contravariant, the ring relation `σ' ∘ νs = νs ∘ σ` becomes
`Spec σ' ≫ Spec νs = Spec νs ≫ Spec σ`.

- `spec_map_ofHom_comm` turns a commutative square of ring endomorphisms into
  one of `Spec`, in this reversed form.
- For a chart endomorphism `g` over `Spec ν`, the induced endomorphisms commute
  with the automorphisms induced by `σ` and `σ'`. This is checked through the
  projections of the fibre products, with the ring relations above:
  - `traitEndStrictChart_galois`: `g_σ' ≫ t = t ≫ g_σ` on the strict chart, for
    `t = traitEndStrictChart` and `g_σ = strictChartGalois f σ`;
  - `traitEndSpecial_galois`: `s_σ' ≫ s = s ≫ s_σ` on the special fibre, for
    `s = traitEndSpecial` and `s_σ = strictChartSpecialGalois f σ`;
  - `traitEndGeneric_galois`: the same relation on the generic fibre over
    `K^nr`, for `traitEndGeneric` and `strictChartGenericGalois`;
  - `traitEndGeometricGeneric_galois`: `e_σ' ≫ e = e ≫ e_σ` on the geometric
    generic fibre, for `e = traitEndGeometricGeneric` and
    `e_σ = traitNearbyGenericGalois f σ`.

## Input identification

`traitEndInputIso_galois`: take the relation `eT : g_σ' ≫ t = t ≫ g_σ` on the
strict chart, with `t = traitEndStrictChart` and `g_σ = strictChartGalois f σ`
(the conclusion of `traitEndStrictChart_galois`). The two composites `L(t ≫ g_σ)^* B^nr ⟶ (Lg^* B)^nr` agree. They are built
from `traitEndInputIso` and the identifications `L(g_σ)^* B^nr ≅ B^nr`. This is
`leftDerivedUpperStarCompOfEq_inputCoherence` of
`Langlands.Correspondence.Laumon.ChartModelGaloisIntertwining`, applied with the
projection of the strict chart.

These squares are the inputs of `chartModel_vanishing_intertwining` for the
endomorphisms induced by an automorphism of the end trait, such as the
reflection `t ↦ −t` (Laumon (1987), printed p. 163).
