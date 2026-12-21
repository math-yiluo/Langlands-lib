# Realizing both long images on the same exponent line

The diagram in AGIKMS, Theorem 6.5.1, Step 1 (pp. 114–115), uses
two factorizations of long intertwining operators and a common middle
identification. `PacketSeries.Columns` constructs the resulting images
and the slices needed for the paired action from calculations in the
maximal Levi.

Fix a quotient \(q\) of the standard GL representation, a quotient
\(p\) of the residual induction and an identification \(e\) of the
maximal inducing space with the tensor product of their targets.
`TensorLine` requires the two inner tensor identities of `TensorImage`
at every parameter and identifies induction of the inner long operator
with the prescribed arrow. Write \(a_s\) for evaluation of the inner
embedding at the identity followed by the value map of the direct
induction. It suffices to check
\[
 a_s(e^{-1}(x\otimes y))=a_0(e^{-1}(x\otimes y)).
\]
Tensor extensionality gives equality after precomposing with \(e^{-1}\),
and surjectivity of \(e^{-1}\) gives equality on all vectors.
`TensorLine.image` then uses surjectivity of the two quotients,
`TensorImage.inner` and `Image.ofInner`. In particular the compact
value map is \(a_0\) throughout the family.

For the right side use the Weyl translate of the maximal series, with
the same underlying value space. Both columns have the same projections
\(q,p\), with \(q\) supplied by `PairedExtension.Standard`. The given
inner equivalence at zero acts by the standard GL twist on pure tensors
and fixes the second factor. Induction in stages gives the middle
equivalence. The two quotients and this equivalence are precisely those
in `WeylDiagram.Slices.ofTensor`, so the three comparison equalities
needed there are reflexive. The maximal horizontal operator is an input.
These constructions leave its regularity and the individual inner
factorizations to be checked in applications.
