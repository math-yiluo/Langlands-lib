# The local points of `GL_{r+1}` and the matrix group `GL_{r+1}(F_p)`

The module `Langlands.Automorphic.GeneralLinearLocalChart` (namespace
`Langlands.Automorphic.GeneralLinearLocalChart`) compares two models of `GL_{r+1}` at a finite
place `p` of a number field `F`:

- `PlaceGroupPoints F GL (.inr p)`: the local points of the group scheme
  `GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))`, with the evaluation topology;
- `FiniteLocalGL F (r + 1) p`: the matrix group over the completion, with the canonical `p`-adic
  topology `(CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1)`. This is the
  model used by `HasSphericalHeckeCharacterOn` in
  `Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationStatement`.

It transfers spherical Hecke characters from the first model to the second.

## Declarations

- `canonicalTopology F r p`: the canonical `p`-adic topology on `FiniteLocalGL F (r + 1) p`.
- `topology_eq`: the matrix-units topology on `GL (Fin (r + 1)) (placeCompletion F (.inr p))`
  equals `canonicalTopology F r p` (the Library's `FiniteAdelicGL.localGL_topology_eq`).
- `localChart F r p`: the isomorphism of topological groups from the local points to
  `FiniteLocalGL F (r + 1) p` with its canonical topology. As a group isomorphism it is the
  Library's coordinate isomorphism `GroupScheme.GeneralLinear.affinePointsEquiv`
  (`localChart_apply`).
- `mem_glIntegralSubgroup_iff`: a point lies in `GL_{r+1}(O_p)` (the Library's
  `TraceFormula.glIntegralSubgroup`) if and only if its image under `localChart` lies in the
  spherical subgroup `Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r`.
- `totallyDisconnectedSpace`: the local points form a totally disconnected space.
- `integralOpenSubgroup F r p`: `GL_{r+1}(O_p)` as an open subgroup of the local points, and
  `isCompact_integralOpenSubgroup`: it is compact.
- `localHaar F r p`: the image of the spherical Haar measure `Unramified.sphericalHaar` under
  `localChart⁻¹`. It is a Haar measure (`localHaar_isHaarMeasure`), `localChart` carries it to
  the spherical Haar measure (`measurePreserving_localChart`), and `GL_{r+1}(O_p)` has mass one
  (`localHaar_integralOpenSubgroup`).
- `hasSphericalHeckeCharacterOn_comp_symm`: let `ρ` be a representation of the local points, `W`
  a subspace, and `χ` a character of the corner `Corner (localHaar F r p) (integralOpenSubgroup F r p)`.
  If `HasCornerCharacterOn (localHaar F r p) (integralOpenSubgroup F r p) _ ρ W χ` (module
  `Langlands.Representation.Hecke.CornerGroupTransport`), then
  `HasSphericalHeckeCharacterOn (ρ ∘ localChart⁻¹) W (χ ∘ cornerCoordinateEquiv …)`, where
  `cornerCoordinateEquiv` (module `Langlands.Representation.Hecke.CornerCoordinateTransport`) is
  the algebra equivalence of Hecke corners given by pullback along `localChart`.

## Proofs

`localChart` is the Library's homeomorphism `TraceFormula.localGLHomeomorph`, whose target
topology is rewritten by `topology_eq`. Membership in `GL_{r+1}(O_p)` is integrality of the matrix
entries and of the entries of the inverse, on both sides; the Library's
`FiniteAdelicGL.localIntegral_eq_sphericalSubgroup` identifies the matrix-side subgroup with the
spherical subgroup. Total disconnectedness is pulled back from `GL_{r+1}` over the local field
`F_p` (`LocalFieldTopology.generalLinear_totallyDisconnectedSpace`, with
`FiniteCompletion.isNonarchimedeanLocalField`).

`localHaar` is a Haar measure as the image of one under a topological group isomorphism. Measure
preservation is `MeasurableEquiv.map_map_symm`. The mass of `GL_{r+1}(O_p)` is the spherical
mass of its image, which is `1` (`Unramified.sphericalHaar_self`), because `GL_{r+1}(O_p)` is the
preimage of the spherical subgroup. The Hecke statement is
`HasCornerCharacterOn.comp_symm` for `localChart`: `HasSphericalHeckeCharacterOn` is by
definition `HasCornerCharacterOn` for the spherical Haar measure and the spherical subgroup.
