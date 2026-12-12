# The Hilbert embedding furnished by a parabolic evaluation

`hilbertEmbeddingFromParabolicEvaluation` starts with an irreducible
unitary Hilbert representation of an inner-type real reductive group,
an admissible unitary representation of the zero Levi, and an
imaginary split exponent. A nonzero linear evaluation between the
Harish-Chandra spaces has the inducing covariance under the compact
Levi, the zero-Levi Lie algebra, the split component, and the
nilradical. The result is a complex-linear isometric embedding into
normalized induction that intertwines the full group.

The inducing representation gives admissible normalized induction.
The smooth compact-picture comparison and `parabolicFrobenius` give
an intertwiner on the Harish-Chandra spaces. Its kernel is contained
in the kernel of evaluation, so it is nonzero. Since the split
exponent is imaginary, normalized induction is unitary.
`harishChandraHilbertEmbedding` globalizes the intertwiner as an
isometric embedding.

The passage from the parabolic covariance to the induced realization
is the one used in Langlands, *On the classification of irreducible
representations of real algebraic groups* (1973), §4,
equations (4.8) and (4.12) in the UBC typesetting.
