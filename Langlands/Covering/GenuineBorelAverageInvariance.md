# Invariance of iterated block averages

`borelConstantTerm_mul_of_rational` proves left invariance of the iterated Borel average under a compatible lift of the adelic upper unitriangular group. The input function on the cover need only be invariant under that lift on the rational upper unitriangular group. The assertion concerns the iterated averages as defined by Lean's Bochner integral, which takes value zero on nonintegrable functions. It makes no claim of integrability or of an identification with a single integral.

## Quotient coordinates

The construction `matrixQuotientMulEquiv` is the action of two invertible rational matrices on a rectangular matrix over the additive quotient of the adeles by the number field. On an adelic representative it sends \(X\) to \(MXN\) with the two matrices embedded diagonally. This descends because a rational change of representative makes a rational change in the product. The quotient map gives continuity, and the specified inverse matrices give the inverse action. Uniqueness of Haar probability gives the change of variables for arbitrary integrands through a measurable equivalence.

## Iteration

The argument uses the block identity `blockUnipotent_mul_eq_mul_blockUnipotent` in `GenuineBlockAverageCalculus`. Moving a rational upper unitriangular element with diagonal blocks \(A,D\) past the radical replaces \(X\) by \(A^{-1}XD\). The quotient change of variables thus preserves rational invariance at each step. Translation on the quotient gives invariance under the entire block being averaged. Each previous block radical is normalized by every upper unitriangular element, so its invariance survives each later average pointwise. Induction over the list of blocks and `invariant_borelLift_of_block` finish the proof. This derivation uses no exchange of integrations.
