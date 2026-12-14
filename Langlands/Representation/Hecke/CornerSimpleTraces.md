# Simple modules and matrix traces at one level

`LevelCorner.algEquiv` packages the normalized comparison between the level algebra and the compact-open Haar corner as a unital algebra equivalence. Multiplicativity is `toCorner_mul`, and the unit is preserved because the linear equivalence is surjective.

The module connects the algebraic criteria of `SimpleModuleTraceZero` with smooth representations using the corner realization theorem in `SimpleCornerRealizationProof` and the character formula in `CornerTrace`. It treats groups and representation spaces in `Type`.

* A simple corner module is isomorphic to the space of fixed vectors of a smooth irreducible representation. Restricting this isomorphism to complex scalars transfers a uniform bound on the ranks of such fixed spaces to `SimpleModuleRankBound` for the corner.
* If smooth irreducibles are admissible, the character on a corner test is the trace on this fixed space. Conjugating the operator by the same isomorphism proves `SimpleModuleTraceZero` when all admissible characters vanish on the test.
* Composing an arbitrary matrix representation of the level algebra with the inverse comparison gives a matrix representation of the corner. The finite-length argument in `SimpleModuleTraceZero.matrix_trace` then gives trace vanishing for the original representation.
