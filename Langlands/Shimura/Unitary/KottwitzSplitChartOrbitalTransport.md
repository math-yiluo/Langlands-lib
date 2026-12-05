# Scalar extension, regularity and norm association at a split chart

Let `c` be an unramified chart above a prime `p` at which every place of `E` splits in `K`,
`D` a test datum with unramified extension `L`, and write `G(ℚ_p)` and `G(L)` for the groups
of the chart and of the test datum. `baseCoordinates` and `extensionCoordinates` (module
`KottwitzSplitChartCoordinates`) identify them with `Π_{w upper} GL_n(K_w) × GL_1(ℚ_p)` and
`Π_{w upper} GL_n(K_w ⊗[ℚ_p] L) × GL_1(L)`. This module collects the facts about scalar
extension `x ↦ x_L = D.extendPoints x` and about the centralizers that are used to compare
orbital integrals in these coordinates.

## Scalar extension in coordinates

- `extensionCoordinates_extendPoints_fst`: the component of `x_L` at an upper place `w` is the
  image of the component of `x` under `K_w → K_w ⊗ L`. It follows from
  `extendPoints_eq_basePointsMap` and `extensionChart_baseChange`.
- `extensionCoordinates_extendPoints_snd`: the multiplier coordinate of `x_L` is the image of
  the multiplier coordinate of `x` under `ℚ_p → L`, through `algebraMap_baseField_comp`.

## Regularity

- `isRegularSemisimple_baseCoordinates`: if `x` is stably conjugate to a regular semisimple
  `gamma` (`IsRegularSemisimple D.geometric gamma`), the components of `x` at the upper places
  have separable characteristic polynomial (`charpoly_chart_of_isStablyConjugate`,
  `separable_chart_of_isRegularSemisimple`).
- `isRegularSemisimple_generalLinear_one`: every element of `GL_1` of a field is regular
  semisimple, since its characteristic polynomial is `X - a`.

## Centralizers and norm association

- `commute_of_commute_extendPoints`: if the chart components of `x` have separable
  characteristic polynomials, any two elements of `G(L)` commuting with `x_L` commute. Their
  `L ⊗ A`-parts commute by `commute_of_commute_changeCoefficients` (module
  `KottwitzSplitChartTangentHaar`), and their multipliers lie in the field `L`.
- `eq_map_of_isNormAssociatedHaar`: assume that for every place of `K` above `p` the chart
  matrix of `x` has separable characteristic polynomial (the hypothesis `hxs`). Let `h ∈ G(L)`
  with `N(h⁻¹ δ φ(h)) = x_L`, where `φ` is the Frobenius twist and `N` the ordered norm. Let `Ψ`
  be an isomorphism of topological groups from the centralizer of `x` to the twisted centralizer
  of `δ` acting by `t ↦ h t_L h⁻¹`. Then every pair `(mx, md)` of norm associated measures
  (`IsNormAssociatedHaar`, module `KottwitzSplitChartRegularParts`) satisfies `md = Ψ_* mx`.
  Without the separability hypothesis the statement fails: for `x = δ = h = 1` any `y` is a norm
  conjugator, and Dirac measures at non-commuting points give a counterexample.

  Proof. Norm association gives `y` with `y⁻¹ N(δ) y = x_L` and `(t ↦ y⁻¹ t y)_* md = (t ↦ t_L)_*
  mx`. Since `N(h⁻¹ δ φ(h)) = h⁻¹ N(δ) h`, the element `h⁻¹ y` commutes with `x_L`. Scalar
  extensions of elements of the centralizer of `x` also commute with `x_L`. By the previous item,
  which uses the separability hypothesis, these two commute, so `y⁻¹ Ψ(t) y = t_L`. Hence the images of `md` and `Ψ_* mx` under
  `z ↦ y⁻¹ z y` agree. That map is a measurable embedding of the closed twisted centralizer, so
  `md = Ψ_* mx`.

## Topology of the unramified extension

- `extension_localData_topology_eq`: the topology of the local data of `D.extension` is the
  canonical topology of the `p`-adic field. Both are the `ℚ_p`-module topology
  (`eq_moduleTopology`).
- `extensionGeneralLinearCanonicalEquiv m`: the identity of `GL_m(L)` as an isomorphism of
  topological groups from the topology of the local data (used by `extensionCoordinates`) to the
  canonical topology (used by the spherical Hecke algebras).

## Sources

The module follows no specific published proof. The determination of the twisted centralizer
measure by the ordinary one is the regular semisimple case of the measure normalization of
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
nulle* (2011), §I.2.5, and of Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter 1, §3, printed p. 20, for the unitary group at a
split prime. It is proved here as the Library's `normConjugator_on_sigmaCentralizer`
is for `GL_n`.
