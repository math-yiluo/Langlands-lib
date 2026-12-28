# The archimedean estimate for cuspidal insertions

`RealEpsilonBound.Statement` gives a criterion for the estimate in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.7.3 (7), pp. 1232–1233. The intended input is the cuspidal class
\(\epsilon^K_{\tilde M}(f)\) for a \(K\)-finite test, as in IX.8.9,
pp. 1140–1143. The statement applies to any class with the specified
properties.

For `X : RealLevi`, `Compact X` is the quotient of compact smooth tests by
the common kernel of the regular orbital integrals. Identify the real
height space \(E\) with `X.Z` by \(e\). For \(q\) in the almost compact
quotient, `slice X b q x` is the compact class of the cutoff by
\(b_x\circ H\), where \(b_x(e(x))=1\). The cutoffs can vary with \(x\).
The class \(q\) must belong to `X.finiteClasses`, so it has a representative
whose translates under `X.r` span a finite-dimensional space.

The following are inputs to the criterion.

* Every slice lies in a subspace \(C\) of compact classes, intended to be
  cuspidal. For the elliptic height forms \(I_i(x)\), `FiniteTypes` is the
  compact spectral support condition. If all functions
  \(k\mapsto f(r_k y)\) lie in a fixed finite-dimensional space on the
  translating group, only a fixed finite set of elliptic rows can occur,
  independently of \(f,y,x\). This is the upper support inclusion used in
  the compact type comparison of MW IV.3.4, expressed via matrix coefficients.
* Each elliptic evaluation of the slices is Schwartz in \(x\). On \(C\)
  each representation row \(J_\pi(x)\) is a finite linear combination of
  the \(I_i(x)\) with coefficients independent of \(x\). This expresses the
  reduction modulo properly induced distributions.
* A family of endomorphisms indexed by \(Z\) preserves \(C\). The forms on
  it have eigenvalues \(\chi_i(z)\) and \(\nu_\pi(z)\), respectively.
  For each \(i\) only finitely many \(\pi\) have \(\nu_\pi=\chi_i\).
  In the application one uses the part of the enveloping algebra centre
  transverse to the split height direction, with the split character fixed.
  The eigenvalue and finiteness hypotheses are explicit.

There is a single finite set \(T\) of elliptic indices for all slices.
The functions \(r_\pi(x)=J_\pi(x)(\mathrm{slice}(q,x))\) are Schwartz,
and a nonzero one has \(\nu_\pi=\chi_i\) for some \(i\in T\). Consequently
only finitely many \(\pi\) contribute. For any size function \(m\) on the
representations and each natural number \(N\), a common constant bounds
\[
 (1+|m(\pi)|+\|p\|)^N
       \bigl(|r_\pi(p)|+|\widehat r_\pi(p)|\bigr).
\]
Here the hat uses the negative Fourier phase with \(2\pi\) in the exponent.
Reversing the frequency gives the same estimate for the opposite convention.
