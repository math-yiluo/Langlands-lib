# Isolating a supercuspidal summand by spherical characters

`SpectrumTest.SupercuspidalSupport` requires that every summand of nonzero coefficient have a local constituent at the designated place which is the division transfer of a supercuspidal representation.

## Origin and proof

The isolation condition used in `SpectrumTest.exists_eigenvalue_match` concerns equality of Hecke characters. The rigidity theorem `divisionAlgebraSupercuspidalRigidity` instead uses common finite constituents. The following argument connects these hypotheses.

At a place outside the finite support, `SpectrumTest.line` gives a one-dimensional space of level invariants for each summand of nonzero weight. On a nonzero vector in that space the corner action vanishes exactly when the character vanishes, by `SummandFactorization.cornerAction_local`. Thus equality of the characters gives the same annihilator on the two chosen vectors. `Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff` yields the local equivalence in `SpectrumTest.localEquiv`. Composing the second local embedding with this equivalence gives `SpectrumTest.commonConstituent`.

For a central division algebra of dimension `(r + 1)²` satisfying `IsTwoPlaceDivisionDatum`, `SpectrumTest.isolated_of_supercuspidalSupport` now applies rigidity. The two closed irreducible subrepresentations have the required supercuspidal transfers by the support condition, and they have a common constituent everywhere outside the finite support. Equality of subrepresentations implies equality of their underlying summands.
