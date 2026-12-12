# Compact character projector identities

The proof of `CompactCharacterProjectorConvolution` starts by weighting the
action of \(\rho(x)\) with \(\operatorname{tr}\tau(x^{-1})\) and integrating.
Expanding this trace in a basis expresses the vector integral as a sum of
averaged rank-one intertwiners.

For \(\tau=\rho\), `compactSchurAveraging` computes each rank-one average.
The trace of \(w\mapsto \ell(w)v\) is \(\ell(v)\), so the sum of the
dimension-scaled averages reconstructs \(v\) in the basis. For inequivalent
types, every averaged intertwiner vanishes by Schur's lemma.

Changing the convolution variable by left multiplication by \(y\) turns
\(x^{-1}y\) into the inverse of the new variable. The proof moves the trace
sum and complex conjugation through the integral. The resulting trace of the
weighted action, composed with \(\rho(y)\), gives the dimension-normalized
idempotence and orthogonality identities.
