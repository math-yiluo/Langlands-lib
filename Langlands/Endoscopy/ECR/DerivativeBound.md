# Preservation of the trace bound under symmetric differentiation

Fix a positive block size and an admissible irreducible outside type.
`SymmetricBlocks.dualSelector` transports the selector for the two outer
blocks to the tensor product of the type with its conjugate smooth dual.
It has the same evaluation map as the original selector. This places
ordinary and twisted selection in the same outer model.

`derivative_bound` relates the ordinary derivative of the underlying
class and the twisted derivative of an actual finite-length extension.
Apply `TraceBound.actual` to its normalized Jacquet module with the
induced involution, rewrite the ordinary Jacquet class by
`jacquetK0_class`, and apply `TraceBound.select` with `dualSelector`.

`characterDerivative_bound` generalizes the result to an arbitrary
`TraceBound` by induction. A fixed term reduces to `derivative_bound`
by the character formula on finite-length representations. A silent
term retains the Jacquet class with zero twisted contribution by
`TraceBound.silent_class` before selection. Linearity handles sums.

This gives a derived iteration lemma for the derivative and finite
characters in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Appendix C.2–C.3. The source Haar measure in the character map and the
Levi Haar measure can be chosen independently.
