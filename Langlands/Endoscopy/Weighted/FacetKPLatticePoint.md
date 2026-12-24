# Moy–Prasad lattices determine a point of the reduced building

This module proves `Langlands.Endoscopy.Weighted.Facet.KPLatticePointStatement`
(module `Langlands.Endoscopy.Weighted.FacetKP`) as the theorem

    Langlands.Endoscopy.Weighted.Facet.kpLatticePoint : KPLatticePointStatement.{u}

## Statement

Let `𝔅` be a valid Kaletha–Prasad building assignment (`𝔅.IsValid`), `F` a
nonarchimedean local field, `G` a connected reductive `F`-group, and
`P = (𝔅.datum F G hG).base` with apartment axioms `hP`. Let
`L = kpLieFiltration (𝔅.datum F G hG) hP` be the Moy–Prasad Lie lattices
(Kaletha–Prasad, *Bruhat–Tits theory: a new approach*, §13.3), and let `hL`
state that they are compatible with the reduced building quotient. Let `y, y'`
be points of the reduced building with

    L.lieFiltrationOnBuilding hL y d = L.lieFiltrationOnBuilding hL y' d   for every d : ℚ.

Then `y = y'`. The statement also assumes that every datum of `𝔅` satisfies
unramified descent. The proof does not use this hypothesis.

## Proof

1. **Common apartment.** The building axiom of the valid assignment
   (`(h𝔅 F G hG).existenceOfBuilding.building`) gives common translated
   apartments (`ValuationBuildingData.SatisfiesBuildingAxiom.hasCommonApartments`).
   So there are `g ∈ G(F)` and apartment points `x, x'` with
   `y = g • P.apartmentMap x` and `y' = g • P.apartmentMap x'`. It suffices to
   show `x = x'`.
2. **Transport to the apartment.** By
   `LieFiltrationData.lieFiltrationOnBuilding_smul_apartmentMap`, the lattice at
   `g • P.apartmentMap x` and depth `d` is the image of
   `L.lieFiltrationReal x d` under `Ad(g)`, and likewise for `x'`. The map
   `Ad(g) = GenericLie.adjoint 𝒪[F] g` is injective, with left inverse
   `Ad(g⁻¹)` (`GenericLie.adjoint_mul`, `GenericLie.adjoint_one`). Taking images
   under an injective linear map is injective on submodules
   (`Submodule.map_injective_of_injective`). So
   `L.lieFiltrationReal x d = L.lieFiltrationReal x' d` for every rational `d`.
3. **Apartment case.** `ParahoricBuildingData.eq_of_lieFiltrationReal_eq`
   (module `Langlands.Geometry.Building.KPLieLatticePointSeparation`), applied
   with the proved statements `centralizerModel`, `affineRootGroupModel` and
   `minimalCongruentOrder`, gives `x = x'` from equality at positive rational
   depths. This uses the root-block decomposition of the lattices and the root
   filtrations of the apartment. Its Markdown page describes the argument.

The private lemma `adjoint_injective` records step 2's injectivity of `Ad(g)`.

## Scope

The theorem proves exactly `KPLatticePointStatement`. Only the lattices at
positive rational depths enter the proof. The unramified-descent hypothesis of
the statement is not used.

## Sources

- T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach*, New
  Mathematical Monographs 44, Cambridge University Press, 2023.
  Definition 4.1.26 for the valid assignment, whose building axiom supplies the
  common apartments. (7.6.2), printed p. 266 (PDF p. 297), for the quotient
  construction of the reduced building. §13.3.1 and §§13.3.3–13.3.4, printed
  pp. 470–471 (PDF pp. 501–502), for the lattices `𝔤_{x,r}` and
  `𝔤_{g·x,r} = Ad(g) 𝔤_{x,r}`.

## Provenance

Derived. The proof combines the building axiom of the valid assignment, the
chart formula of `lieFiltrationOnBuilding`, and the apartment result
`ParahoricBuildingData.eq_of_lieFiltrationReal_eq`.
