# Rigidity and multiplicity one for the supercuspidal division class, from the comparison

The module `Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityProof` proves
`isFiniteConstituent_of_equiv`, `divisionAlgebraSupercuspidalRigidity_of_inputs` and
`divisionAlgebraSupercuspidalMultiplicityOne_of_inputs`.

## Declarations

- `isFiniteConstituent_of_equiv`: a finite constituent at a finite place of a representation of
  the adelic points is a finite constituent of every equivalent representation (compose the
  embedding with the equivalence).
- `divisionAlgebraSupercuspidalRigidity_of_inputs`: `DivisionAlgebraSupercuspidalRigidityStatement`
  follows from the inputs of `divisionAlgebraSupercuspidalUniqueness_of_inputs`; it is its first
  clause.
- `divisionAlgebraSupercuspidalMultiplicityOne_of_inputs`:
  `DivisionAlgebraSupercuspidalMultiplicityOneStatement` follows from the same inputs. If `T'` is
  a closed irreducible subrepresentation isometrically equivalent to a member `T` of the class,
  then `T'` is in the class (its finite constituents are those of `T`, by
  `isFiniteConstituent_of_equiv`), and `T`, `T'` have a common finite constituent at every finite
  place (the second clause of `divisionAlgebraSupercuspidalUniqueness_of_inputs` gives one for
  `T`). The first clause, with no exceptional place, gives `T = T'`.
