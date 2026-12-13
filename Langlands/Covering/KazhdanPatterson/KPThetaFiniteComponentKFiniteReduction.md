# Finite local isotypy from two compact-finite residue properties

`kpThetaFiniteComponentKFiniteReduction` proves the implication from
`KPExceptionalResidueLocalFactorizationKFiniteStatement` and
`KPExceptionalResidueNonvanishingKFiniteStatement` to `KPThetaFiniteComponentKFiniteStatement`.
It is the compact-finite analogue of `kpThetaFiniteComponentFromResidueInputs`.
These are conditional assertions about given continuations and residues. The
implication supplies neither input and does not construct a continuation or residue.

For fixed cover and rational lift, `kpThetaFiniteComponentKFiniteProperties_of_residueInputs`
works throughout on the submodule \(F\) of archimedean compact-finite Eisenstein sections.
Meromorphy of the completed L-functions and density of the common domain give a
nontrivial residue filter. `IsKPExceptionalResidue.map_add_smul_kFinite` gives linearity
on \(F\). The local embedding at a finite place has trivial archimedean projection, so
`kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one` gives equivariance
on \(F\).

Apply `isRightTranslationIsotypic_of_factorization` with the local intertwiner \(I\)
corestricted to its range. This surjection intertwines by the intertwining identity for
\(I\), and its kernel lies in that of \(I\) by projection from the subtype. Local
factorization gives a spanning family of maps \(T\) into \(F\) with
\(Ix=0\Rightarrow\theta(Tx)=0\). Thus the maps \(Ix\mapsto\theta(Tx)\) are well defined
and equivariant, and their images span the residue space. Nonvanishing gives a nonzero
map among them. Finally specialize to the rational lift of the Hilbert-symbol cover.
