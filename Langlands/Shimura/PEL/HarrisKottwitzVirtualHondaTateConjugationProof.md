# Proof of complex conjugation on the elliptic field

`KottwitzPointCount.virtualReferenceConjugation` proves
`VirtualReferenceConjugationStatement`. The proof develops the ellipticity
argument in Kottwitz, *Points on some Shimura varieties over finite
fields*, proof of Lemma 18.1, printed p. 438.

Put \(M=K[g]\). For a complex embedding \(\tau\) of \(M\), the proof
first places \(z=\tau(g)\) in the spectrum of \(1\otimes g\) in
\(\mathbf C\otimes_{\mathbf Q} A\). Otherwise the operator of multiplication
by \(z-1\otimes g\) would be injective on the complexification of \(M\)
by flatness, hence surjective by finite dimensionality. Evaluating a
preimage equation for \(1\) at \(\tau\) gives a contradiction.

`spectralEllipticity_of_isElliptic` puts all roots of the real chart
matrices on the circle with squared radius equal to the multiplier.
The complex splitting gives pairs of matrices consisting of a chart
matrix and its entrywise conjugate. For a point off the circle both
resolvents would be units, the second by conjugating the first at the
conjugate point. The spectrum calculation therefore gives
\(z\overline z=c(\gamma)\).

Applying \(\tau\) to \(gg^*=c(\gamma)\) and cancelling \(z\) now gives
conjugation on \(g\). On \(K\) the claim follows from `embedding_cmConjugation`.
Induction on the generated algebra completes the proof, using commutativity
in the target to reverse the factors of a product.
