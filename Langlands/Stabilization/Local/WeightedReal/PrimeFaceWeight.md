# Theta quotients on intermediate faces

`PrimeFaceWeightStatement` concerns the coefficients in the triangular
expansion `PrimeFaceExpansionStatement`. It is a consequence of the
ordinary theta definition and the projection of simple roots to Levi
spaces. The application is to Arthur, *An introduction to the trace
formula* (2005), §17, (17.9), pp. 97–98, where the theta factors occur
in the inversion for prime coefficients.

Fix a chamber \(P\) in a Levi space \(a\) and a face \(K\subseteq P\),
using positive root sets. There is a smooth function \(W\) on the whole
real spectral space with
\[
 \theta_P=\theta_P^K W.
\]
Here \(\theta_P^K\) is the factor for \(P\cap M_K\) in the Levi root
system of \(K\), still evaluated in \(a\). If \(K=P\), the function is
\(\theta_P\). It vanishes whenever the spectral parameter kills a simple
root of \(P\) outside `faceIndices a P K`, the set of simple roots
vanishing on \(K\).

For \(K\subseteq Q\subseteq P\), restrict the parameter to the face
space of \(Q\), and denote its orthogonal extension back to \(a\) by
\(\Lambda_Q\). The corresponding identity on the smaller space is
\(\theta_Q=\theta_Q^K W(\Lambda_Q)\). Both identities are asserted even
at zeros of the factors. This is useful for comparing the face expansion
on a chamber with the expansion on one of its walls.
