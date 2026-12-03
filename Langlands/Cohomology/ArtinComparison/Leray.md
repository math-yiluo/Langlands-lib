# The Leray reduction for Artin comparison

Write \(\epsilon\) for the classical morphism of sites of a complex scheme
locally of finite type. The proposition `UnitIsIso X R` requires the unit
\(F\to\epsilon_*\epsilon^*F\) to be an isomorphism on finite locally
constant étale module sheaves. `HasAcyclicInverseImage X R` requires
\(R^q\epsilon_*\epsilon^*F=0\) for the same coefficients and every
positive degree \(q\). The two statements prefixed `ArtinComparison` apply
these requirements uniformly to smooth finite type complex schemes.
In degree zero the two cohomology functors are their section functors.
`cohomologyZeroIsoOfUnit` compares them by applying sections to the unit
and using `directImageSectionsIso`.

For an analytified coefficient with vanishing higher direct images,
`AcyclicResolution.compComparison` compares the derived composite of
classical direct image and étale sections to the derived étale sections
of the direct image. The source of this map identifies with classical
cohomology by `directImageSectionsIso`. The comparison applies direct
image to an injective resolution and uses the vanishing to obtain a
resolution of the direct image. `directImage_preservesInjectiveObjects`
makes its terms acyclic for étale sections, so `isIso_compComparison`
makes the map invertible. `compComparison_naturality` gives naturality
on every morphism of finite locally constant étale coefficients after
applying `inverseImage`.

`cohomologyIsoOfUnitAndAcyclic` applies étale cohomology to the unit and
then inverts the composite-functor comparison. The resulting isomorphism
has the coefficient category and the two cohomology functors of
`ArtinCohomologyComparisonStatement`. The theorem
`artinCohomologyComparison_of_unit_and_acyclic` obtains that proposition
under the two geometric hypotheses.

This is the Leray step of SGA 4, Tome 3, Exposé XI, Théorème 4.4(iii),
printed pp. 74–75 (PDF pp. 77–78,
`sga4-1973-tome3-deligne-xvii-original-scan`). Parts (i) and (ii) give,
respectively, the coefficient equivalence used for the unit and the
higher-direct-image vanishing used for acyclicity.
