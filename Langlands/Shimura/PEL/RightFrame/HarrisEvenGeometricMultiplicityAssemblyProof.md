# Assembly of the geometric endpoint with multiplicity in universe zero

`harrisEvenGeometricMultiplicityAssembly` proves
`HarrisEvenGeometricMultiplicityAssemblyStatement.{uV, uW}`. The proof assembles the
geometric endpoint from the one-place division datum and the representability,
occurrence and middle-degree Galois statements on every datum.

The division datum gives the algebra with involution, its Harris signature charts
and the local hypotheses for transfer at the place below the given supercuspidal
place. The proof applies representability to the fourteen geometric prerequisites
and the division hypothesis. It obtains coarse rigidity at each small level from
`cmSmallLevelRigidity` and `CMSmallLevelRigidityStatement.rigid` and uses the relative
dual scheme theorems on the same tower.

The given local component is witnessed by a presentation with factors in universe
`uW`. An all-local irreducible presentation of the same cuspidal realization has
factors in universe zero. Local smooth isomorphism of the two irreducible components
at the chosen place carries supercuspidality to this presentation.

The occurrence statement supplies the transfer and its middle-degree occurrence at
the same small level. The Galois statement uses this output with Mathlib's standard
derived categories, in universe `1` for the étale module sheaves and for the modules
over the coefficient integers. It gives the positive multiplicity and representation
in Clozel's arithmetic normalization. The final step applies `universeLift` to the
presentation witnessing the attached spectrum. The identity
`universeLift_spectralSystem` preserves the spectrum, so the same representation,
rank and Euler polynomial identities establish the conclusion in the desired factor
universe.

The assembly follows the source-to-statement derivation in
[Assembly of the geometric endpoint of Harris's Theorem 1.2 with multiplicity](HarrisEvenGeometricMultiplicityAssemblyStatement.md).
The transfer and Galois normalization are those of Clozel (1991), Théorèmes 5.3 and
5.7, printed pp. 141–144. The CM signature datum uses Harris (1997), §§1–2, printed
pp. 79–80 and 88–89. The multiplicity form is described in Henniart (2001), §5.5,
printed pp. 178–179.
