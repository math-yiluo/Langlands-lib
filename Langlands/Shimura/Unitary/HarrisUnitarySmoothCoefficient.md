# Smoothness of finite-dimensional norm-one coefficients

The hypothesis `IsHarrisUnitaryDifferential` tests the action of the
coefficient representation on vectors and linear functionals. Choose a
finite basis and apply it to the matrix entries of
\(\Phi(t)=\rho(\exp(tY))\) for a real tangent \(Y\). Translating the
one-parameter subgroup gives \(\Phi'(t)=\Phi(t)C\) at every \(t\), where
\(C\) is the matrix of the prescribed Lie action of \(Y\). The product
\(\Phi(t)\exp(-tC)\) has zero derivative, hence is the identity by evaluation
at \(t=0\). This proves the exponential formula for the actual group
representation.

The formula shows in any finite basis that the action is smooth along
\(Y\mapsto\exp(Y)g\), since the coefficient formula consists of a continuous
linear map of \(Y\), the matrix exponential and a fixed right factor.
Taking matrix coefficients is a continuous linear operation on the
coordinate matrix. For the inverse group element, use
\((\exp(Y)g)^{-1}=g^{-1}\exp(-Y)\).

These facts supply the smooth coefficient operations in the trivialization
of the induced representation in Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second
edition, VII.2.3, printed p. 140. The source ID is
`borel-wallach-2000-continuous-cohomology-2nd-ed` and the retained PDF SHA-256
is `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
