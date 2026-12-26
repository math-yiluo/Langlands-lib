# Descent at every point of the constructed Bruhat–Tits building

`Langlands.Geometry.Building.constructedCharacterMoyPrasad` proves
`ConstructedCharacterMoyPrasadStatement`. The imports in
`Langlands.Geometry.Building` are `KPCharacterMoyPrasadBuilding`,
`KPCharacterMoyPrasadDescentProof` and `BruhatTitsCompletionCertificateProof`.

The two lemmas in `ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift`
apply to any `P` satisfying the apartment axioms and any special apartment
lift `L` over the maximal unramified extension `K` of `F`. Let `ι` be scalar
extension on points and `U` the upstairs `reducedMoyPrasad` filtration for `L`.

* `comap_reducedMoyPrasad_eq` writes the rational building point as `y = g • [x]`.
  Its image under `L.buildingMap` is `ι(g) • [L.e x]`. Compute the two
  filtrations by conjugation and use `L.comap_characterMoyPrasad_eq` at `x`.
  Inverse image under `ι` commutes with these conjugations because
  `ι(g⁻¹zg) = ι(g)⁻¹ι(z)ι(g)`. This gives the identity
  `ι⁻¹ U(L.buildingMap y,r) = P.characterMoyPrasad hP y r`.
* `comap_reducedMoyPrasadPlus_eq` uses `reducedMoyPrasad_antitone` and
  `mem_iSup_depth_gt` to test membership upstairs at some `s > r`.
  Apply the weak identity at that `s` and `mem_characterMoyPrasadPlus`
  downstairs. This works also at `r = 0`.

Finally take the single assignment `A` from `bruhatTitsCompletionCertificate`.
Its validity gives the necessary apartment axioms in the affine-root-system
clause for `P = (A.datum F G hG).base`. The certificate supplies the
unramified descent property for that very datum. `P.unramifiedApartmentLift`
supplies an actual special torus with a compatible lift, and the preceding
lemmas apply to all such lifts. Thus the result requires only the local field
and an affine connected reductive group, in either characteristic.

These are the pullback and strict-union formulas of Moy–Prasad, *Jacquet
functors and unrefined minimal K-types*, §3.2, p. 103, in the base-field
scale. The special-apartment and conjugation conventions follow
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §9.8 and §13.2,
especially Proposition 13.2.5(1)–(2). The detailed sources and the distinction
between torus filtrations are recorded in `KPCharacterMoyPrasad.md`.
