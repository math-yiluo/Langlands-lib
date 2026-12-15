# Haar measure and twist in the signature coordinates over the real subfield

`realBaseSignatureHaar` transports the product of the measures at the complex factors along the inverse of `realBaseSignatureProduct`. For Haar measures at every factor this gives a Haar measure by the finite product theorem and transport by a topological group isomorphism.

`realBaseSignatureProduct_twist` evaluates the infinite twist at each real embedding. In signature coordinates it is the inverse on units composed with the corresponding algebra involution. `realBaseSignatureInclusion_twist` gives the same compatibility on the inclusion of an individual factor.

## Origin and proof

These identities follow from `divisionRealBaseInfiniteTwist_apply` by writing a point as the image of a point over the CM field. Evaluate after inclusion into the adeles, commute the involution with this inclusion and the local projection, and apply `isRealFactorChart_signaturePlaceChart`. For the inclusion formula, use injectivity of the product chart. The chosen coordinate has the stated twist and the remaining coordinates are identities.
