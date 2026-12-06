# Compactness of the regular elliptic real slice centralizer

The denominator in the ordinary elliptic orbital formula is the total Haar
mass of the real slice centralizer. This module proves that the centralizer of
a regular elliptic real point in \(G_1=\{g:|\nu(g)|=1\}\) is compact and that
every Haar measure on it has finite, strictly positive total mass. The
centralizer is the subgroup `sliceCentralizer` used for the ordinary orbital
quotient. [Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, p. 659](https://doi.org/10.1007/BF02100620)

At each real place, `exists_signature_orthonormal_eigenbasis` gives an
eigenbasis \(U\) of the elliptic point in which the signature form is
diagonal with entries \(\pm1\). Regularity makes the eigenvalues distinct.
The commuting relation then makes the matrix of any slice centralizer
element diagonal in \(U\), since its \((i,j)\) entry is zero whenever the
eigenvalues at \(i\) and \(j\) differ.

The signature adjoint acts on the diagonal entries \(w_i\) by complex
conjugation. The similitude relation gives \(|w_i|^2=\nu(x)\) for a
centralizing element \(x\), and \(|\nu(x)|=1\) gives \(|w_i|=1\). At each
place the operator norm of the matrix of \(x\) is at most
\(\|U\|\|U^{-1}\|\). The sum of those placewise bounds bounds all the
placewise matrices together. The centralizer is closed, so
`isCompact_of_isClosed_of_pointMatrices_norm_le` gives its compactness.

`harrisRegularEllipticSliceCentralizerVolume` uses finite mass on compact
sets and nonzero total mass of a Haar measure to prove
`HarrisRegularEllipticSliceCentralizerVolumeStatement`.
