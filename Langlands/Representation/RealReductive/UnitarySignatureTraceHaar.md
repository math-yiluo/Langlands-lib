# Two-sided trace-normalized Haar on a signature group

The pairing on the skew-adjoint Lie algebra is
\(B(X,Y)=\operatorname{Re}\operatorname{tr}(XY)\).
`nondegenerate_matrixRealTraceForm_signature` gives nondegeneracy.
Conjugating both arguments multiplies their product on either side by
mutually inverse matrices, so cyclicity of trace proves adjoint invariance.
The exponential Haar normalization of `AdjointHaar` therefore gives
`signatureTraceHaar` with trace density one and both left and right
invariance. Uniqueness at that density identifies it with
`definiteSignatureTraceHaar` at the all-positive signature. The product
of these measures on a finite family of equal-rank signature groups also
has trace density one by multiplication of the factor densities.

If the signs are all equal, the signature matrix is a scalar matrix
\(\pm I\). Its adjoint is the ordinary conjugate transpose, and the
signature group is compact by `definiteSignatureUnitaryEquiv`.
