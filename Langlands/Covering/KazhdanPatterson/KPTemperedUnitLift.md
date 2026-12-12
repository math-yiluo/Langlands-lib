# Unitary scalar lifts through refinement

`UnitLift` requires one central lift of a prescribed tuple of block scalars
that acts by a scalar of norm one. The tests in `UnitBlocks` are precisely
these conditions for the singleton tuples supported on one block with entry
the uniformizer raised to the cover degree. Multiplication and inversion of
witnesses give the corresponding rules on tuples. Finite induction gives the
uniformizer test for an arbitrary subset of blocks. Surjectivity preserves the
tests on a quotient.

For `unitLift_refined`, repeating a scalar on the blocks of a refinement
preserves the embedded matrix by the coarsening identity. The old lift lies
in the finer Levi and is central there. The normalized Jacquet quotient
retains its scalar because conjugation by a central element has trivial
modulus. Surjectivity of the coinvariant projection then suffices. This is
the part of the proof of Zou, Lemma 3.19 that preserves the old tests when a
new cut is introduced.
