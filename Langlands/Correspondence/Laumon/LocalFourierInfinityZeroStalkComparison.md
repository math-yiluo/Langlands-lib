# Comparison of the infinity-to-zero Fourier stalks

`localFourierInfinityZeroStalkComparison` proves
`LocalFourierInfinityZeroStalkComparisonStatement`. For a lisse sheaf
\(F\) on \(\mathbf G_m\) with punctured infinity restriction isomorphic
to \(V\), it identifies the degree \(-1\) finite-origin chart stalk for
\(j_!F[1]\) with the degree-one stalk defining the local transform of \(V\).
These are isomorphisms of the underlying coefficient modules. The comparison
is the stalk consequence of Laumon's Lemme (2.4.2.1)(ii), printed p. 162,
with the degree convention of Définition (2.4.2.3), printed p. 163.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The source closed point maps to infinity because the end coordinate
reduces to zero. Naturality of the projective infinity section and
the target projection identify the image of the rational closed pair
with `finiteFourierInfinityPoint` at the origin. Their lifts to the
strict special fibres give the required equality of geometric points.

On the punctured source trait the pullback of \(j_!F[1]\) factors
through \(\mathbf G_m\). The restriction of \(j_!F\) to \(\mathbf G_m\)
recovers \(F\), and exact pullback carries its degree-zero complex to
the degree-zero complex of the restricted lisse sheaf. The lisse
isomorphism to \(V\) and compatibility of pullback with shifts give
the \(V[1]\) representative (`zeroExtendedShiftInfinityRepresentative`).
`boundedConstructibleShiftObjIso` identifies the underlying complex of a
shifted bounded constructible complex with the shifted underlying complex.
This part of the file uses the same derived categories as the definition of
`zeroExtendedShift`. The rest of the file uses the derived categories of
the local Fourier comparison.

Weakly étale exchange (`nonempty_vanishingCyclesPullbackIso`) pulls back
the vanishing cycles of the global kernel to those of the pulled-back
kernel. The kernel comparison
identifies that input with the local kernel shifted by \([2]\).
Commutation of vanishing cycles with shifts brings both shifts outside
the cycles. Pullback composition at the identified strict points gives
an isomorphism of stalk coefficient complexes. Commutation of the stalk
with shifts and the cohomology shift take degree \(-1\) to degree \(1\)
of the unshifted local cycles.
