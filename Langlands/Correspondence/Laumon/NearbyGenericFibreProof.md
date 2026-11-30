# Nearby cycles with an algebraically closed generic field: the proof

`Langlands.Henniart.Laumon.nearbyGenericFibreComparison_spec` proves
`NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)). The module
assembles the five parts of the statement from theorems proved in the following modules.

1. Unique lifts: `existsUnique_algebraicGenericClosure_lift`
   ([`NearbyGenericFibreLift`](NearbyGenericFibreLift.md)).
2. Invertibility: `isIso_nearbyGenericFibreComparison`
   ([`NearbyGenericFibreIso`](NearbyGenericFibreIso.md)).
3. Galois actions: `nearbyGenericFibreComparison_action`
   ([`NearbyGenericFibreGalois`](NearbyGenericFibreGalois.md)).
4. Specialization: `chartSpecialization_comp_nearbyGenericFibreComparison`
   ([`NearbyGenericFibreSpecialization`](NearbyGenericFibreSpecialization.md), which uses
   [`NearbyCyclesGenericRestriction`](NearbyCyclesGenericRestriction.md)).
5. Coefficients: `nearbyGenericFibreComparison_extendScalars`
   ([`NearbyGenericFibreCoefficients`](NearbyGenericFibreCoefficients.md), which uses
   [`NearbyCyclesExtendScalarsId`](NearbyCyclesExtendScalarsId.md)).

The proof term is the anonymous-constructor tuple of these theorems. Their types are the clauses
of the statement as written, so no conversion beyond unfolding the statement is needed.

## Mathematical content

Parts 2–5 rest on two facts. The map `Spec Ω_a ⟶ Spec Ω_s` is a universal homeomorphism,
because `Ω_a` is purely inseparable over the separably closed field `Ω_s`. And the model `M_a`
differs from `M_s` only in its geometric generic fibre, replaced along the base change of this
map. The pullback exchange of such a replacement is invertible (weil-conjectures,
`NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isUniversalHomeomorphism_of_eq`). It is
compatible with automorphisms of models, with specialization and with change of coefficients by
the corresponding weil-conjectures laws for pullback exchanges. The sources for the independence
of nearby cycles from the choice of geometric generic point are listed on the statement's page.
