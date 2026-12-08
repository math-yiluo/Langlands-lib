# Integral congruence for a Hermitian adjoint

Let \(H\) be an invertible Hermitian matrix over a local ring. Write \(\rho(x)=H^{-1}x^*H\) for its adjoint involution on matrices, with \(x^*\) the conjugate transpose. If \(s\) is an invertible matrix fixed by \(\rho\), then \(Hs\) is also invertible and Hermitian. Given a unit trace and unit norm normalization in the coefficient ring, the integral basis theorem makes each of \(H\) and \(Hs\) congruent to the identity. Composing the two basis changes gives an integral unit \(u\) satisfying \(u^*Hs u=H\). Taking \(g=\rho(u)\) gives \(gs\rho(g)=1\).

The definition `fixedPlaceAdjointNormalizer` uses the trace and norm theorems for an unramified fixed place to choose \(g\) over its valuation ring. This includes residue characteristic two.
