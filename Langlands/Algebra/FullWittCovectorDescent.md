# Faithfully flat descent of full Witt covectors

For an embedding \(A\to B\) of coefficient algebras, a full Witt covector
over \(B\) comes from \(A\) if every entry belongs to the image. Lift the
entries separately and pull back the ideal that bounds the tail. The
pullback is nilpotent with the same bound, since the algebra map is
injective. `descendAlongEmbedding` gives the lifted covector.

For a faithfully flat extension, the entries lie in the image of \(A\)
exactly when their images via the two inclusions in \(B\otimes_A B\) agree.
The proof uses the degree-zero part of the additive Amitsur complex.
After tensoring with \(B\), multiplication of the first two factors gives
a contraction, and faithful flatness reflects exactness. Applying the
equalizer identity to every entry gives the faithfully flat equalizer for
full Witt covectors.
