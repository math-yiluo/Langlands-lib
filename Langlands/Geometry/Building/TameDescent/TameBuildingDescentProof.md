# Tame descent through the inertia fixed field

The module `Langlands.Geometry.Building.TameDescent.TameBuildingDescentProof`
proves `TameBuildingDescentStatement` (module
`Langlands.Geometry.Building.TameDescent.BuildingDescent`) as the theorem
`Langlands.Geometry.Building.tameBuildingDescent`: Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (Cambridge, 2023), Theorem 12.9.2, for a tamely ramified
finite Galois extension `L / F`.

## Source

The proof follows the inertia tower in Kaletha–Prasad, §12.9.1 and
Theorem 12.9.2, printed pp. 463–464. Those pages separate the tame part of the
ramification, whose index is prime to the residue characteristic, from the
unramified degree, which may be divisible by it. The authors' *Corrections and
additions* of 1 November 2024, pp. 47–48, concern the finite-action descent
used above the inertia fixed field. The metric comparison is the pullback
along the fixed-point identification, as in Remark 12.7.2, printed p. 459.

## Results used

- `unramifiedFiniteBuildingDescent` (module
  `…TameDescent.FiniteUnramifiedBuildingDescentProof`): the unramified finite
  case `UnramifiedFiniteBuildingDescentStatement`, applied to `U / F`.
- `totallyRamifiedTameBuildingDescent` (module `…TameDescent.BuildingDescentProof`):
  the totally and tamely ramified case
  `TotallyRamifiedTameBuildingDescentStatement`, applied to `L / U` and the base
  change `G_U`.
- `galoisBuildingAction` (module `…TameDescent.GaloisActionProof`) and
  `galoisBuildingActionUniqueness` (module
  `…TameDescent.GaloisActionUniquenessProof`): existence and uniqueness of the
  Galois action on the building of a base change.
- From `…TameDescent.RamificationTower`: the inertia fixed field
  `tameDescentIntermediateField F L`, which is Galois over `F`, with
  `tameDescentIntermediateField_index` (index `1` over `F`),
  `tameDescentIntermediateField_topIndex` (index `[L : U]` over `U`),
  `tameDescentIntermediateField_degree` (`[L : U] = e`) and
  `tameDescentIntermediateField_residueChar` (equal residue characteristics).
- From `…TameDescent.TowerAction`, `…TameDescent.TowerFixedPoints` and
  `…TameDescent.TowerApartments`: the transported restriction
  `relativeGaloisBuildingAction` with its properties, the comparison
  `towerBuildingComparison` and the induced upper map `towerUpperMap`, its
  equivariance `towerUpperMap_smul`, the fixed-point image
  `range_towerDescentMap`, and the composition of apartment comparisons
  `HasTameApartmentComparison.tower`.
- `exists_galoisInvariantMetric` (module `…TameDescent.InvariantMetric`) and
  `hasTameMetricComparison_of_fixedPoints` (module
  `…TameDescent.FixedPointMetric`): the metric clause.

Here `…` stands for `Langlands.Geometry.Building`.

## Proof

Let `U` be the inertia fixed field of `L / F`. The normalized ramification
index of `U / F` is one and that of `L / U` is the degree `[L : U]`, which
equals the full index `e`. The residue characteristics of `U` and `F` agree,
so the tameness hypothesis `¬ char 𝓀[F] ∣ e` becomes `¬ char 𝓀[U] ∣ [L : U]`.

Galois action existence supplies a Galois action `ρ₁` on the building of
`G_U` and a Galois action `ρ₂` on the building of `(G_U)_L`. The unramified
finite case gives an embedding `emb₁ : B(G) → B(G_U)` onto the `ρ₁`-fixed
points, and the totally ramified case gives `emb₂ : B(G_U) → B((G_U)_L)` onto
the `ρ₂`-fixed points. The given action `ρ` of `Gal(L / F)` on `B(G_L)`,
restricted to `Gal(L / U)` and transported along the tower comparison
`B((G_U)_L) ≅ B(G_L)`, is again a Galois action; by uniqueness it equals `ρ₂`.

The composite embedding is `emb₂` followed by the tower comparison, after
`emb₁`. It is injective because each factor is. It is equivariant because the
tower isomorphism on rational points identifies successive scalar extension
`G(F) → G(U) → G(L)` with direct extension `G(F) → G(L)`. Its image is the
`ρ`-fixed set: on the `Gal(L / U)`-fixed points the action of `Gal(L / F)`
factors through the quotient `Gal(U / F)`, which acts as `ρ₁` there, so the
points fixed by all of `Gal(L / F)` are the images of the `ρ₁`-fixed points.

The affine apartment maps and the cocharacter maps of the two steps compose,
with normalized factor `e · 1 = e`. For the metric clause, the action `ρ`
preserves a complete nonpositively curved metric realization of `B(G_L)` by
the finite orbit construction, and for every `ρ`-invariant realization the
induced metric on the fixed set pulls back along the composite embedding to a
metric realization of `B(G)`.
