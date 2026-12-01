# Local charts of the unit group of a finite algebra over a number field

The module `Langlands.GroupScheme.FiniteAlgebraSplitLocalChart` (namespace
`Langlands.GroupScheme.FiniteAlgebraUnits.PlaceChart`) describes the local points at a finite
place of the unit group scheme of a finite-dimensional algebra over a number field, as a
topological group.

Setting: `E` is a number field, `A` a finite-dimensional `E`-algebra, `p` a finite place, and
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`. This is the Library's unit group
scheme, the `divisionGroup` of `Langlands.Shimura.HarrisClozel` when `A` is a division algebra.
Its local points are `PlaceGroupPoints E G (.inr p)`, and `E_p = FiniteCompletion E p`.

The split chart and its Hecke statement cover the split places of a central division algebra.
There the restricted tensor-product trace factorization and the Hecke-class finiteness statement
use, respectively, the local points and the matrix model `FiniteLocalGL E (r + 1) p`.

## Declarations

- `placeChart A p t`: for an `E_p`-algebra isomorphism `t : E_p ⊗[E] A ≃ₐ C` onto a finite free
  `E_p`-algebra `C` with its module topology, the isomorphism of topological groups
  `G(E_p) ≃ₜ* Cˣ`. It is the Library's `FiniteAlgebraUnits.affinePointsEquiv` followed by
  `Units.mapEquiv t` (`placeChart_apply`), and the module
  `Langlands.GroupScheme.FiniteAlgebraLocalPointTopology` supplies its topological part.
- `totallyDisconnectedSpace`: `G(E_p)` is totally disconnected.

For a split chart `s : E_p ⊗[E] A ≃ₐ M_{r+1}(E_p)`:

- `matrixChart A p r s : G(E_p) ≃ₜ* GL_{r+1}(E_p)` with the matrix-units topology, and
  `matrixMulEquiv A p r s` the underlying group isomorphism onto `FiniteLocalGL E (r + 1) p`.
- `splitChart A p r s`: the same group isomorphism as an isomorphism of topological groups onto
  `FiniteLocalGL E (r + 1) p` with its canonical `p`-adic topology (`splitChart_apply`). It is the
  chart `localChart p s` of `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`.
- `integralOpenSubgroup A p r s`: the open subgroup of `G(E_p)` whose chart image lies in
  `GL_{r+1}(O_p)`. As a subgroup it is the comap of the Library's
  `GeneralLinearGroup.integralSubgroup` (the form used by
  `DivisionAlgebraProductTraceComparisonStatement`). It is compact
  (`isCompact_integralOpenSubgroup`), and `mem_integralOpenSubgroup_iff` says that membership in
  it is membership of the chart image in the spherical subgroup.
- `localHaar A p r s`: the pullback of the spherical Haar measure under `splitChart`. It is a Haar
  measure, `splitChart` carries it to the spherical Haar measure
  (`measurePreserving_splitChart`), and the integral subgroup has mass one
  (`localHaar_integralOpenSubgroup`).
- `hasSphericalHeckeCharacterOn_comp_symm`: let `ρ` be a representation of `G(E_p)`, `W` a
  subspace and `χ` a corner character for `(localHaar A p r s, integralOpenSubgroup A p r s)`. If
  `HasCornerCharacterOn … ρ W χ`, then
  `HasSphericalHeckeCharacterOn (ρ ∘ splitChart⁻¹) W (χ ∘ cornerCoordinateEquiv …)`, where
  `cornerCoordinateEquiv` (module `Langlands.Representation.Hecke.CornerCoordinateTransport`) is
  the algebra equivalence of Hecke corners given by pullback along `splitChart`.

## Proofs

`placeChart` is `pointChartHomeomorph` for `B = E_p`. Its hypotheses hold because `E_p` is a
nontrivial, Hausdorff, locally compact, second countable topological field
(`AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace`,
`finiteCompletion_secondCountableTopology`).

For total disconnectedness, take `C = E_p ⊗[E] A` with its module topology and `t` the identity.
`C` is homeomorphic to some `Fin m → E_p` (`exists_coordinateHomeomorph`), which is totally
disconnected since `E_p` is a nonarchimedean local field. `Cˣ` injects continuously into `C`, so
it is totally disconnected, and `placeChart` transports this to `G(E_p)`.

The matrix algebra carries its module topology, the product topology
(`IsModuleTopology` for `Fin (r + 1) → Fin (r + 1) → E_p`). The canonical `p`-adic topology on
`FiniteLocalGL E (r + 1) p` equals the matrix-units topology
(`GeneralLinearLocalChart.topology_eq`), which gives the continuity of `splitChart` in both
directions. Membership in `GL_{r+1}(O_p)` and in the spherical subgroup agree by the Library's
`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`. Compactness is the preimage under a
homeomorphism of the compact `GL_{r+1}(O_p)`. The measure statements and the Hecke transfer
follow the module `Langlands.Automorphic.GeneralLinearLocalChart`: image measure,
`MeasurableEquiv.map_map_symm`, `Unramified.sphericalHaar_self`, and
`HasCornerCharacterOn.comp_symm` (module `Langlands.Representation.Hecke.CornerGroupTransport`).
