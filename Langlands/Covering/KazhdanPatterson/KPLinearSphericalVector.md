# Spherical vectors in the ordinary cuspidal closure

For a cuspidal operator realization with trivial split centre action,
`kpLinearArchAction` is the action of the infinite adelic factor on the
canonical Hilbert closure of the form classes. It uses the inverse of
`GeneralLinearGroupPoints.adelicHomeomorph` to express a matrix as a point
of the group scheme, then applies `kpLinearClosureAction`.
`kpLinearPlaceMap_adelic` identifies the finite local inclusion under the
same homeomorphism by its compatibility with insertion at one place.

`exists_kpLinearSphericalVector` shows that sphericity at infinity supplies a
single nonzero vector in this closure fixed by the standard infinite compact
and by the spherical subgroup at every finite place outside a finite set.
This simultaneous invariance is useful for constructing averages that
preserve a vector. It follows internally from smoothness and the canonical
realization completion.

Indeed, choose a nonzero compact-fixed form at infinity. Smoothness of the
finite adelic representation implies that the local integral subgroups fix
this form at cofinitely many places. They agree with the spherical subgroups
in the local matrix model. Use the unitary central character to take the
band inner product, embed the form into its Hilbert completion, and transport
it through the isometric embedding of `exists_canonicalRealizationCompletion`.
Its range is the required closure, and both maps are injective. The adelic
intertwining identity and compatibility of the completed action with the
compact and finite operators transport the two invariance properties.
