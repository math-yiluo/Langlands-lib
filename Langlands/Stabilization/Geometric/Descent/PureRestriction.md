# Restriction of pure cocycles

For a [component](../Frame.md) \(A\) over \(F\), `Equivalent` compares
cochains by a coboundary in its simply connected cover. This implies
`Frame.SameImage`, where the coboundary may be taken in the ambient
group. Both relations are equivalence relations by multiplication and
inversion of the elements giving the changes.

Fix a [map of algebraic closures](../LocalProduct.md) over \(K/F\).
The cochain `restriction` takes the value at the restricted automorphism,
pulls the point back along the chosen embedding, and uses the inverse
of the base change equivalence on points. This gives a cochain in the
actual cover of the [base-changed component](PureFamilyLocalization.md).
Continuity of restriction and the commutation law for the embedding
give local constancy and the crossed law for a restricted cocycle.

The same commutation law identifies [local comparison](PureTransportLocal.md)
in the global cover with `Equivalent` for the restricted cochains.
For the ambient group one also uses compatibility of projection with
base change. `same_restriction_iff` then gives the comparison equation
with a witness in the global group over the local closure.
Consequently `SameImage` passes to restrictions. Over number fields
`same_of_real` proves the converse from just the real restrictions
**assuming** the [derived image principle](../DerivedImageRealPlacesStatement.md)
and that the composite from the cover exhibits the derived subgroup.
