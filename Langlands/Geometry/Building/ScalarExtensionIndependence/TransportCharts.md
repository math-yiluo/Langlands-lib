# Affine charts, transports and tower comparisons of apartments

Small lemmas on apartment charts and on the transport of apartment classes along isomorphisms
of tori and groups (`KPApartmentData.transport`, `apartmentTransportEquiv`,
`reducedBuildingTransportEquiv`, modules `CrossTorusApartment` and `CrossTorusReducedBuilding`).

## Statements

- `KPApartmentData.vadd_of_basepoint`: let `β` be a map of apartments and `lin` a linear map of
  real cocharacter spaces. If `β (w + c) = lin w + β c` holds on representatives at one point
  `c`, then `β (w + x) = lin w + β x` holds at every point `x`. Write `x = w' + c` and use
  additivity of `lin`.
- `KPApartmentData.apartmentTransportEquiv_symm_vadd`: the inverse of the apartment transport
  along `e : S ≅ S'` sends a translate by the class of `v` to the translate by the class of
  `(cocharacterRealCongr e).symm v`.
- `KPApartmentData.reducedBuildingTransportEquiv_symm_smul`: the inverse of the building
  transport along `f : G ≅ H` intertwines the action of `g` with the action of
  `rationalPoints.map f.inv g`.
- `KPApartmentData.reducedBuildingTransportEquiv_symm_apartmentMap`: the inverse of the building
  transport sends the apartment point of `y` to the apartment point of the inverse apartment
  transport of `y`.
- `cocharacterRealCongr_symm_tmul`: `(cocharacterRealCongr e).symm (r ⊗ ν) = r ⊗ (ν ≫ e.inv)`.
- `isLargestSplitSubtorus_id`: the identity of a split torus is a largest split subtorus.

## Proofs

The statements about inverses follow from the corresponding forward statements
(`apartmentTransportEquiv_vadd`, `translationSpaceTransportEquiv_mk`,
`reducedBuildingTransportEquiv_smul`, `reducedBuildingTransportEquiv_apartmentMap`) by applying
the equivalence to both sides. For the identity, it is a closed immersion, and every
homomorphism from a split torus factors through it uniquely.
