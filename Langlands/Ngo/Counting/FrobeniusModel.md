# Rational and integral points in Frobenius coordinates

`FrobeniusModelStatement` isolates the group and integral point inputs to
the coset description in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, proof of Proposition 8.2.5, p. 145. Take a nonarchimedean local field
\(F\) and identify its completed maximal unramified extension with a valued
extension \(E\) by an \(F\)-isomorphism matching the valuation rings. Let
\(\tau\) be the automorphism transported from a lift of geometric Frobenius.

For an affine group \(G\) of finite type over \(F\) and a smooth integral
model \(N\) with geometrically connected fibres, extension
\(i:G(F)\to G(E)\) satisfies `IsFrobeniusModel` for the integral subgroups
\(K=N(\mathcal O_F)\), \(U=N(\mathcal O_E)\) and the automorphism \(\rho\)
induced by \(\tau\). This means that

* \(i\) is injective with image the fixed subgroup of \(\rho\),
* \(i^{-1}(U)=K\) and \(\rho^{-1}(U)=U\), and
* every \(g\in U\) admits \(d\in U\) with \(g\rho(d)=d\).

The last equation permits changing a representative of a twisted fixed
coset by right multiplication with an integral element. The formulation
keeps the original rational points and integral subgroup for use with
their Haar measures.
