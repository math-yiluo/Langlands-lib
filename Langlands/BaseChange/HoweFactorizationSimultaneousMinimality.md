# A common tame Howe factor over two bases

Let \(F\subseteq E\subseteq K\) be finite extensions of \(p\)-adic fields
with \(E/F\) unramified and \(K/F\) tame.
`HoweFactorizationSimultaneousMinimalityStatement` gives a factorization
\(\gamma=\delta y\) for each \(\gamma\in K^\times\). The factor \(y\) is a
principal unit, expressed in the integral closures of both \(\mathcal O_F\)
and \(\mathcal O_E\). The factor \(\delta\) is minimal over \(F\) in
\(F(\delta)\) and over \(E\) in \(E(\delta)\). The two relative ramification
indices agree, as do the normalized orders of \(\delta\) in the two simple
extensions. Some positive power of \(\delta\), with exponent invertible in
\(\mathcal O_F\), belongs to \(F\).

The proof uses the root equation \(\delta^n=\pi^a\zeta\) from
`exists_howeFactorization_rootOfUnity`, the construction of the tame factor
in Waldspurger VII.1. The root equation gives the minimality, ramification
index \(n\), and order \(a\) over \(F\).
`howeFactorizationUnramifiedMinimality` applies the same equation over \(E\)
and gives the same invariants. Raising the equation to a multiple of \(n\)
that incorporates the root-of-unity exponent gives the claimed power in
\(F\). The identity on the underlying elements of \(K\) identifies the two
integral closures via the canonical integer ring. Transport along this
isomorphism preserves the unit and its congruence to \(1\) modulo the maximal
ideal. [Tame Howe factorization](TameHoweFactorization.md)
[Unramified minimality](HoweFactorizationUnramifiedMinimality.md)
[Canonical integer rings](PadicSubfieldNormalization.md)
