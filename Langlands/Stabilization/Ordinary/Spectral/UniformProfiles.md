# Uniform discrete support for projected test families

Arthur, *A stable trace formula III*, §5, pp. 65–66, discusses finiteness in (5.1) as a local factor varies with fixed spectral support. This module gives a sufficient condition on representatives for the ordinary discrete support to be finite over a whole family at fixed radius. The argument extends the single-test method of `VisibleClasses` by using the common profile space of `FiniteProfiles`.

## A common bound

For a projected adelic test on one component, `DiscreteComponent.HasProfile` asks for an ordinary test with bound $b$ giving the prescribed test after restriction to the norm-one subgroup and projection to the central character. The bound controls the finite level and the coefficient space on the infinite compact. `Site.CommonProfiles` allows a separate bound in each component but fixes it across all members of the family. There is no requirement on how the linear section of the central projection chooses its lifts.

## Finiteness

`TraceTerm.meetingParts` consists of the isotypic parts having nonzero intersection with a given subspace. If the subspace is finite-dimensional, choosing one nonzero vector in each intersection gives an orthogonal family and proves `finite_meetingParts`.

For a selected class in a term, a nonzero character implies the integrated action is nonzero in its irreducible model. Apply it to a vector with nonzero image. The image lies in the corresponding isotypic part and satisfies all linear relations among translates of the test. This proves `mem_meetingParts` for any subspace containing the selected translate space.

`DiscreteComponent.finite_profile_support` uses equality of characters on lifts with equal central projection. For the bounded lift, `translateSpace_le_profileSpace` places the image in the same profile space for every member of the family. Under `FiniteProfiles` at the given radius, this space is finite-dimensional in each trace term. Every class with nonzero collected coefficient occurs in a term, so a finite union of images of the sets of parts suffices.

`Site.finite_family_support` takes the union across the components. It bounds all support classes with nonzero character on at least one family member, independently of the number of tests. Applying this to local spectral decompositions still requires representatives with common bounds.
