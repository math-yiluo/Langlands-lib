# Inducing transport on translated coefficient fibers

The actual product-induced functions in Waldspurger IV.1 and V.3 admit a pointwise translation and a change of normalization. This module derives their compatibility with the change of inducing representatives used in VI.1.

`conjugateValue_natural` computes both transports on a pure tensor. Conjugation preserves the vector and the underlying smooth functional, and transport acts by the inducing equivalence on the vector and by inverse pullback on the functional.

`normalizedTranslated_natural` evaluates the translated functions at each point of the ambient product group. The positive Levi and full parabolic models have the same pointwise values under their normalization equivalence. In the tensor of the inducing representation with its smooth dual, Schur's lemma equates the transports from the two composite inducing equivalences. The admissibility and irreducibility hypotheses apply to the inducing representation.
