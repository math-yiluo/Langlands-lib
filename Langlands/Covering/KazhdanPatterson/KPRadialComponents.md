# Simultaneous radial globalization in comparison coordinates

`KPRadialComponentsStatement` starts with the global cover data, an identification of the two models of each finite completion by a homeomorphic field isomorphism, and a finite family of components at distinct places, including at least one supercuspidal. The number field is totally complex with compact additive adelic quotient. Fix one further finite place $w$.

`kpRadialComponents` gives one ordinary cuspidal realization trivial on the split centre, with unitary central character, spherical at infinity and admitting integral fixed vectors outside the displayed places and $w$. It gives a family of ordinary radial powers with nonzero infinite trace at the initial test. The prescribed components occur up to unramified unitary determinant twists. At $w$ it gives a further component with trivial twist. This component is obtained from the realization and its isomorphism class is unspecified. As required by `KPTraceCoverData.Component`, its scalar character is trivial on $\mu_n$.

## Proof

Transport the prescribed representations along the field isomorphisms and use `kpRadialGlobalization`. The finite transport argument of `KPGlobalizeComponents` realizes the unramified twists in the comparison coordinates. The nonzero trace gives sphericity at infinity by `kpRadialSpherical`.

Identify the scalar characters of the twisted components with restrictions of the global central character by intertwining the scalar matrices. They are trivial on the local $n$-th roots of unity. The integral vectors at the remaining places away from $w$ now allow `kpLastPlaceTorsion` to give the same triviality at $w$. Transport the square-integrable component at $w$ back to the comparison model. Its local occurrence identifies its scalar character, supplied by admissible Schur theory, with the restriction just considered. A local splitting and the identity twist then provide the last component and its realized model.

This is an internal combination of radial globalization with the scalar compatibility and field transport results.
