# The Moy–Prasad Lie lattices of a Bruhat–Tits assignment descend to the reduced building: proof

Module `Langlands.Endoscopy.Weighted.FacetKPAdjointCompatibleProof`.

## Result

`Langlands.Endoscopy.Weighted.Facet.kpAdjointCompatible : KPAdjointCompatibleStatement.{u}`.

The statement `KPAdjointCompatibleStatement` (module `Langlands.Endoscopy.Weighted.FacetKP`)
quantifies over:

* a Bruhat–Tits assignment `𝔅 : KPBuildingAssignment.{u}` with `𝔅.IsValid`, whose data all
  satisfy unramified descent;
* a nonarchimedean local field `F` and a group scheme `G` over `F` with `hG : IsConnectedReductive G`;
* a proof `hP` that the base `(𝔅.datum F G hG).base` satisfies the apartment axioms.

It asserts that the constructed Moy–Prasad Lie lattices `kpLieFiltration (𝔅.datum F G hG) hP`
satisfy `IsAdjointCompatible`. This means they are transported by the normalizer `N(F)` of the
maximal split torus and stabilized by every `G(F)^♯_x`, so they descend to the reduced building
(Kaletha–Prasad §13.3.4 on the apartment).

## Proof

After introducing the binders, the goal is the building result
`Langlands.Geometry.Building.lieFiltrationData_isAdjointCompatible`
(module `Langlands.Geometry.Building.KPMoyPrasadLieAdjointCompatibleProof`) applied to the base
`(𝔅.datum F G hG).base` and `hP`. `kpLieFiltration (𝔅.datum F G hG) hP` unfolds to the
filtration data `lieFiltrationData centralizerModel affineRootGroupModel minimalCongruentOrder hP`
of that base, so `exact` closes the goal.

The proof uses neither the validity hypothesis `𝔅.IsValid` nor unramified descent. The
building result holds for every `ParahoricBuildingData` that satisfies the apartment axioms.

## Source

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §13.3.1 (p. 470),
  §13.3.3–13.3.4 (pp. 470–471), and (7.6.2) (p. 266) for the quotient description of the
  reduced building. The building module's Markdown gives the detailed citations.
- The authors' corrections (version of 1 November 2024), `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, have no entry
  for §13.3.
