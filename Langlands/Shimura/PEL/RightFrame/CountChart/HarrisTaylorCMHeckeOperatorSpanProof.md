# A finite collection of labels for every coefficient place

`cmHarrisHeckeOperatorSpan` applies `cmHarrisTowerSemisimpleHeckeModel`
at the specified small level $U$ to obtain finite-dimensional $K$-spaces $B_i$
with Hecke actions and comparison maps for all coefficient places. Only finite
dimensionality and Hecke equivariance are needed here.

For a label $g_x$ the proof takes the tuple of its double-coset actions in
$\prod_{i<N}\operatorname{End}_K(B_i)$. In `finite_span_family`, a finite basis
of the span is selected from this image, pulled back to finitely many indices
and used to express every tuple as a sum over those indices. Evaluating one
of these equalities at $i$ gives an equality of actions of two Hecke elements,
one a single double coset, the other a $K$-linear combination. Thus the same
coefficients work in every degree, including degrees where $B_i$ vanishes.

`transport_model_action` first transports that equality through the model
comparison over $K_\lambda$, using surjectivity to test both actions on the
entire fixed space. It then conjugates the scalar extensions of the two
endomorphisms by the fixed-vector comparison along $K_\lambda\to K_\lambda$.
This second step matches the tower in the trace definitions. Coefficient change
preserves the raw double-coset functions and maps each coefficient via the
canonical homomorphism. Neither step introduces a Haar volume factor.

This proof uses the fixed-vector model and linear algebra alone. It imposes
no restrictions on the labels and uses no Frobenius eigenvalue estimates.
