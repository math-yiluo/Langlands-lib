# Transport of the geometric-character Moy–Prasad groups between KP realizations

The namespace is `Langlands.Geometry.Building`. This file states
`CharacterMoyPrasadTransportStatement` and does not prove it.

## Statement

Let `F` be a nonarchimedean local field, `G` a group scheme over `F`, and
`P P' : ParahoricBuildingData G` two parahoric building data of `G` with
`hP : P.SatisfiesApartmentAxioms` and `hP' : P'.SatisfiesApartmentAxioms`. The two
data may use different maximal split tori, different centralizer representatives and
different zero data; each has its own reduced building `P.ReducedBuilding`. Let
`θ : G ≅ G` be an automorphism.

The statement asserts:

1. There is exactly one map `Ψ : P.ReducedBuilding → P'.ReducedBuilding` with
   `ValuationBuildingData.IsAdmissibleMap P.toValuationBuildingData
   P'.toValuationBuildingData θ.hom Ψ`. This is KP Definition 14.0.1: `Ψ` is
   `θ`-equivariant, and it maps every apartment `g · A(S)` into an apartment
   `h · A(S')` containing the image of the torus under `θ`, affinely with the linear part
   induced on cocharacters.
2. Every such `Ψ` is bijective, and for every `y : P.ReducedBuilding` and every depth
   `r : ℝ≥0`
   \[
     \theta\bigl(G(F)^{P}_{y,r}\bigr) = G(F)^{P'}_{\Psi(y),r},\qquad
     \theta\bigl(G(F)^{P}_{y,r+}\bigr) = G(F)^{P'}_{\Psi(y),r+},
   \]
   where `G(F)^P_{y,r} = P.characterMoyPrasad hP y r` is the geometric-character
   Moy–Prasad group of `KPCharacterMoyPrasad` and
   `G(F)^P_{y,r+} = P.characterMoyPrasadPlus hP y r` its strict version (the union of the
   groups at depths `s > r`). The image under `θ` is `Subgroup.map` along
   `rationalPoints.map θ.hom`.

For `θ = Iso.refl G` the unique admissible map is the canonical identification of the
reduced buildings of `P` and `P'`, and the statement says that the two realizations give
the same subgroups of `G(F)` at corresponding points. For `P' = P` it is the equivariance
of the family under automorphisms of `G`. At depth zero the groups are the parahoric
subgroups (`characterMoyPrasad_zero`), so the statement includes the transport of
parahoric subgroups.

## Sources and provenance

* Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach*,
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Definition 14.0.1
  (admissible maps) and Lemma 14.0.5, printed p. 491 (existence and uniqueness of the
  admissible map for an isomorphism), with Corollary 4.2.21 for the rigidity behind the
  uniqueness. The Library states this lemma for a building assignment as
  `AdmissibleIsomorphismStatement`; clause 1 here is the same assertion for two
  arbitrary parahoric building data.
* Moy and Prasad, *Jacquet functors and unrefined minimal K-types*,
  `moy-prasad-1996-jacquet`, SHA-256
  `d05b14b4af3a903aa076866169bef1969c33b7ae93be1dd15e40912e3ab2c905`, §3.2,
  pp. 102–103, and Kaletha–Prasad, Definition 13.2.1 and Proposition 13.2.5, for the
  groups `G(F)_{x,r}` and `G(F)_{x,r+}` attached to points of the building.

Clause 2 is derived. The groups `G(F)_{x,r}` of Moy–Prasad depend only on the point of
the building, not on the apartment or the chosen data used to compute them, and an
automorphism of `G` acts on the building compatibly with these groups. In the Library the
family is defined from a choice of data `P`, through a compatible special apartment over
the maximal unramified extension. Clause 2 expresses this independence and functoriality
for the Library's family: it compares the families of two choices along the unique
admissible map.
