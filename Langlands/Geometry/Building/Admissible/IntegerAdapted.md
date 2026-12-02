# Adapted pairs for an integer-valued valuation (KP Definition 14.5.1 and Remark 14.5.2)

This module transcribes the definitions of `Langlands.Geometry.Building.Admissible.Maps` and
`Langlands.Geometry.Building.Admissible.Adapted` that adapted pairs need, from building data over
a nonarchimedean local field to building data `IntegerValuationBuildingData v G` over a field
with an integer-valued valuation, using the enlarged buildings of
`Langlands.Geometry.Building.Admissible.IntegerEnlarged`. KP §14.8 constructs adapted pairs over
a strictly Henselian field; in the Library this is the maximal unramified extension `F^ur`, whose
building data are `MaximalUnramified.BuildingData F G = IntegerValuationBuildingData
(MaximalUnramified.valuation F) G`. The module contains definitions only.

## Definitions

For `f : G ⟶ H` and building data `B` of `G` and `B'` of `H` (same `k`, same `v`):

- `IsChartTorusMap B B' f g h φ`: `B.i ≫ (conjugation by g) ≫ f = φ ≫ B'.i ≫ (conjugation by h)`,
  that is, `f` maps the maximal split torus `g S g⁻¹` into `h S' h⁻¹` through `φ`.
- `enlargedTorusLocus B' j`: the union of the enlarged apartments `h · Ã(S')` whose torus
  contains the image of `j : A ⟶ H`; for a split torus `A` this is KP's `B̃(H)_A`.
- `enlargedChartTranslate B' h φ y₀ w = h · (φ_* w + y₀)`, the translate of `h · y₀` by `w`
  in the apartment `h · Ã(S')`.
- `IsAdaptedChart B B' f g x₀ h φ y₀`: the torus condition and conditions (1)–(3) of KP
  Definition 14.5.1 in the enlarged form of Remark 14.5.2 for the torus `g S g⁻¹`.
- `IsAdaptedPair B B' f a_G x̃ ỹ`: `ỹ ∈ B̃(H)_{A_G}` and, for every chart `x̃ = g · x₀`, a chart
  `ỹ = h · y₀` of an apartment of `H` containing the image of `g S g⁻¹` with `IsAdaptedChart`.

Each field has the same meaning as in the local-field module, and the explanation given there of
why these are the source's conditions (including the corrected comparison of Remark 14.5.2 with
`B(M)_S / V(S/A_G)`, the derivation of the form of condition (2), and the independence of the
chart through KP Proposition 9.7.2(1)) applies verbatim: it uses only the structure of the
building data and of the enlarged building, not the finiteness of the residue field.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1 (printed
p.490), §14.4 (printed pp.497–499), Definition 14.5.1 and Remark 14.5.2 (printed p.500), §14.8
(printed pp.505–508, the strictly Henselian setting), Propositions 9.3.11, 9.7.2 and §9.7.4
(printed pp.337, 369–371). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14 or §9.7.
