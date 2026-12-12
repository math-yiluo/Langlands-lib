# Minimality of a tame factor over an unramified base

Let \(K\subseteq L\subseteq A\) be fields, with \(L/K\) unramified and \(A/L\)
finite. Suppose a factor \(\delta\) in \(A\) satisfies
\(\delta^n=\pi^a\zeta\), where \(\pi\) is a uniformizer of \(K\),
\(n>0\), \(\gcd(a,n)=1\), and \(\zeta^N=1\) for an integer \(N\) that
is a unit in the integer ring of \(K\).
`HoweFactorizationUnramifiedMinimalityStatement` asserts that \(\delta\) is
minimal over \(L\) in \(L(\delta)\), with ramification index \(n\) and
normalized valuation \(a\).

The proof applies `ord_unramified_algebraMap_eq` to give the image of
\(\pi\) order one. In the discrete valuation ring of \(L\), this means that the
image is associated to a uniformizer and hence is irreducible. The identity
\(\zeta=\delta^n\pi^{-a}\) puts \(\zeta\) in \(L(\delta)\), so the root equation
holds inside the simple extension. The unit hypothesis on \(N\) maps to the
integer ring of \(L\). The root-of-unity criterion
`isMinimalOver_of_pow_eq_mul_rootOfUnity` then gives all three conclusions.
This is the base change of the criterion used for the tame factor in the
Howe factorization of Waldspurger VII.1.
[Tame Howe factorization](TameHoweFactorization.md)
