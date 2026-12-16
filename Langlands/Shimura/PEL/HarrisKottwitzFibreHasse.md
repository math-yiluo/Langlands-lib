# The Hasse parameters of the regular geometric fibre

Fix a regular elliptic class for a single Hecke label and the test at the
residue prime. `fixedPoint_identifiedRealization` combines the equivariant
rational isomorphism of `fixedPoint_intertwiner` with the original polarized
matches `fixedPoint_matchesAway` and `fixedPoint_matchesAtP`. The
isomorphism identifies the rational type. Preservation of the polarization
by that isomorphism is not assumed. In particular `fixedPoint_localizes`
uses the marking on the reference induced by a single point to obtain a
global lift for any family of differences on that reference for the fixed
Dieudonné realization.

Given one family of local differences and a global lift,
`regularFibreEquiv_of_localization` uses the pair of Hasse parameters to
choose the objects `VirtualReference.hasseObject`. The identification of
each geometric point and `IdentifiedRealization.unique_class` give coverage.
`hasseObject_isogenous_iff` separates the parameters, and the objects carry
both the rational marking and the prescribed local forms. Thus
`regularFibreEquiv_of_isogenyClasses` applies given a parametrization by
level orbits within each marked isogeny class.

`regularFibreEquiv_of_parity` first disposes of empty local support. In the
other case `supported_fibre_admissible` gives admissibility at the geometric
period. The degree of the fixed field is the degree of the totally real
base times the degree of the algebra. When this product is odd,
`VirtualAdmissible.primitive_differences` and `VirtualDifferences.unobstructed_iff`
give an unobstructed family. For even product the theorem assumes a family
with `FiniteParity` on one reference using `fixedPointDieudonne`.
`VirtualDifferences.exists_localizes_of_unobstructed` then supplies the
global lift in both cases. The parametrization by level orbits within a
marked isogeny class remains a hypothesis of this reduction.
