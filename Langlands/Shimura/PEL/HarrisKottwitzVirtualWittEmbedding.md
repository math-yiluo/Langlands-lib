# Embeddings in the rational Witt field from labeled roots

Given the two labeled Witt roots of the integral element $x$ of the imaginary quadratic field $L$, `WittQuadratic.embedding` realizes the selected embedding in the fraction field of the Witt vectors. By `embedding_spec`, after inclusion into its algebraic closure this agrees on all of $L$ with the chosen comparison of geometric coefficients. `other` precomposes with complex conjugation on $L$.

The difference of the two roots is a unit, so $x$ cannot be rational. In degree two every rational subalgebra containing $x$ is therefore the whole field. Apply this to the preimage of the rational Witt field under the given map to its algebraic closure. Restriction of the codomain and inversion of the inclusion onto its image give the desired embedding.

`embedding_x` and `other_x` identify the values at $x$ with the images of the two Witt roots. Equality on this generator suffices for equality of embeddings, by applying the same subalgebra argument to the equalizer. The Witt Frobenius hence fixes the selected embedding when the Frobenius permutation fixes the complex embedding (`frobenius_embedding`). Otherwise it takes the conjugate embedding to the selected one (`frobenius_other`).
