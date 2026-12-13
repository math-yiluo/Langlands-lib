# Assembling the lift at a finite place

`kpIrreducibleMeticLocalComponentLiftReduction` keeps the linear representation
and component map from the irreducible metic witness. The field completion has
characteristic zero by injectivity of the algebra map. The prescribed splitting
and the finite-place Steinberg kernel character give a `KPSplitSteinbergDatum`.
The inverse Hilbert pairing satisfies the Steinberg relation, so `exists_family`
extends the datum to all ranks. Rewriting by equality at the original rank lets
us use the local product constructions with exactly the given splitting.

For this family, expand the linear metic witness. Its list of blocks is nonempty
since their sizes sum to the positive total rank. On each block, triviality of the
scalar character on the roots of unity gives a compatible genuine central
character by `exists_compatible_centerCharacter_iff`. Apply the forward direction
of the assumed essentially square-integrable correspondence to each block.
The product calculus, using associativity and the one-block theorem, gives an
ambient central character and an induced product of the chosen lifts. The assumed
product irreducibility assertion applies because the linear product is equivalent
to the irreducible witness. Now the assumed compatibility with induction gives
the desired character lift of that same witness.
