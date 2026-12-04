# Intrinsic Levi slices for relative Eisenstein series at arbitrary maximal compact

## Statement

`RelativeEisensteinReferenceSlicesStatement` concerns a standard parabolic family over a
number field \(F\), standard parabolics \(P = P_I \subset Q = P_J\) given as nested
parabolics, the Levi \(M = M_J\) of \(Q\), and a closed matrix embedding of group schemes
\(\rho : G \to \mathrm{GL}_N\) with \(N > 0\) (`IsClosedSubgroup rho`: the underlying morphism of
schemes is a closed immersion). The original compact \(K\) is a maximal
compact subgroup of \(G(\mathbb A)\) and an Iwasawa compact for the smaller parabolic \(P\).
The inducing form \(\psi\) is square-integrable for \(P\) with respect to \(K\) and
\(\rho\). The function \(E(\lambda, g)\) is a supplied continuation of the relative
Eisenstein series of \(\psi\): for each \(g\) it is meromorphic in coordinates on a domain
\(D\) of the complex parameters of \(P\), and for every \(\lambda\) in a sufficiently regular
intrinsic chamber it equals the defining relative series
\(\sum_{\gamma \in P(F)\backslash Q(F)} \psi_\lambda(\gamma g)\), where \(\psi_\lambda\) is
\(\psi\) twisted by the height power of \(\lambda\) for \(K\).

The statement then provides

- a reference compact \(L\): maximal in \(G(\mathbb A)\), Iwasawa for the minimal standard
  parabolic, and with maximal inverse images in the Levi of every standard parabolic;
- one archimedean element \(b\);
- finitely many families \(v_{j,a}\) of square-integrable inducing forms on \(M(\mathbb A)\)
  for the intrinsic parabolic \(P \cap M\), with respect to \(L \cap M(\mathbb A)\) and the
  restriction of \(\rho\);
- ordinary continuations \(S_{j,a}\), meromorphic in coordinates on domains \(U_{j,a}\) and
  equal to the Eisenstein series of \(v_{j,a}\) on a sufficiently regular chamber of the
  intrinsic parameters;
- coefficients \(c(\lambda, l, j, a)\).

Let \(\pi\) restrict parameters of \(P\) to the intrinsic parabolic and
\(U_0 = \bigcap_{j,a} \pi^{-1}(U_{j,a})\). In every real linear coordinate system on the real
parameters, the imaginary trace of \(U_0\) is open and dense. For \(\lambda \in D \cap U_0\),
\(u \in U_Q(\mathbb A)\), \(m \in M(\mathbb A)\) and \(l \in L\),
\[
E(\lambda, u\,m\,l\,b) = \delta_Q^{1/2}(m) \sum_j \sum_a c(\lambda, l, j, a)\,
S_{j,a}(\pi\lambda, m),
\]
where \(\delta_Q^{1/2}\) is the half modulus of \(Q\) evaluated at \(m\).

## Proof

`referenceIwasawaCompact` gives \(L\). The compact-change continuation
`relativeEisensteinCompactContinuation` (module
`AdelicRelativeEisensteinCompactContinuation`) gives \(b\), finitely many square-integrable
cut forms \(\varphi_j\) for \(P\) with respect to \(L\), and linear forms \(\ell_j\). For any
continuations \(S'_j\) of their relative series that agree with absolutely summable defining
sums on a common regular chamber, it gives
\(E(\lambda, g b) = \sum_j e^{\ell_j(\lambda)} S'_j(\lambda, g)\) on the common holomorphy
domain. `relativeEisensteinGenericLeviExpansion` applied to each \(\varphi_j\) at \(L\) gives
the slice families, the continuations \(S'_j\) and their slice formula. The sum of the nonnegative
parts of the thresholds of the \(S'_j\) is a common threshold, also for an empty family, and
bounds the chamber where the comparison applies. A
finite intersection of open dense imaginary traces is open and dense, which gives the
statement about \(U_0\). Taking \(c(\lambda,l,j,a) = e^{\ell_j(\lambda)} C_j(l,a)\) and
distributing the finite sums gives the formula.

## Source

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*
(Clay Math. Proc. 13, 2011), applies Proposition 5 on the Levi \(M_Q\) in §7, printed p. 324,
to the relative Eisenstein series of Proposition 4 (§6, printed pp. 321–322) evaluated at
\(m k\) with \(k\) in the fixed compact. Square-integrable inducing forms follow the
normalization of §2, printed p. 311. The comparison with a reference compact and the finite
slice expansion are a derived construction that reduces this application to ordinary
Eisenstein series of square-integrable forms on the Levi.
