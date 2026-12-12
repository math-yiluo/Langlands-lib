# Convolution of compact character projectors

For a finite-dimensional representation \(\rho\) of a compact group \(K\), set
\(p_\rho(x)=\dim(\rho)\overline{\operatorname{tr}\rho(x)}\).
`CompactCharacterProjectorConvolution` states that under Haar probability
convolution \(p_\rho*p_\rho=p_\rho\) for an irreducible continuous \(\rho\), and
that \(p_\rho*p_\tau=0\) when the irreducible continuous representations
\(\rho\) and \(\tau\) are inequivalent. Convolution uses the integrand
\(p_\rho(x)p_\tau(x^{-1}y)\) at \(y\).

This is the convolution identity from Schur orthogonality. The dimension in
the kernel cancels the reciprocal dimension from averaging an endomorphism
under conjugation. The vanishing for inequivalent types comes from averaging
a linear map between the two representations. The normalized identity
allows a repeated compact character kernel to descend under ordered cyclic
multiplication.
