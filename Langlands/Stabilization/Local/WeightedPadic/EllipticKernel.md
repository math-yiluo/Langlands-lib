# The local trace kernel on the elliptic locus

`TraceCriterion.EllipticKernelReduction` isolates the geometric and spectral inputs to `EllipticPairing` in `TemperedTraceInputs`. All three inputs range over `SourceSpace` over nonarchimedean local fields of characteristic zero. The implication and its inputs are statements.

Write \(G\) for the rational points, \(\theta\) for the twisting automorphism, and \(A=Z(G)^\theta\) for `fixedCenter`. Intersecting the center with the twisted stabilizer of the identity imposes \(z^{-1}\theta(z)=1\). Thus \(z^{-1}y\theta(z)=y\) for every \(z\in A\), and `AdmissibleCharacter` gives \(\omega|_A=1\). For such a character `ellipticKernel` is
\[
 K_{h,f}(Ax,y)=\overline{h(y)}\,\omega(x)\, f(x^{-1}y\theta(x)).
\]
The definition uses `weightedOrbit`, which gives zero if the character fails to kill \(A\).

* `OpenElliptic` asks that the strongly regular elliptic locus be open in \(G\).
* `CompactEllipticStabilizers` asks that for each such point the image of its full twisted stabilizer in \(A\backslash G\) be compact. These two assertions concern the cocharacter criterion `EllipticAt` used in `TemperedTraceInputs`.
* `EllipticKernelExpansion` asks, for an admissible character, for a Haar measure on \(A\) and a quotient measure compatible with the given ambient measure. For each Schwartz–Bruhat \(h\) supported on the locus, one measured family of weighted `TemperedOmega` traces must represent
  \[
    f\longmapsto \int_{A\backslash G}\int_G K_{h,f}(q,y)\,dy\,dq
  \]
  for all Schwartz–Bruhat \(f\) for which the joint kernel has compact support. The weighted trace must be integrable for each such \(f\). The family can depend on \(h\), while the quotient measure must work for all \(h\).

## Relation to the local trace formula

The kernel is taken from J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §§3.1–3.2, pp. 48–49. Here the auxiliary test occupies the conjugated slot so that the variable test enters linearly. The spectral input is a derived formulation motivated by the elliptic specialization in §§5.4–5.5, especially p. 127, and the converse in §6.1, p. 128. The elliptic support is intended to eliminate proper constant terms. A derivation from the truncated formula must justify dropping the cutoff for compact joint support, account for the change from the split fixed center to \(A\) in the spectral weights, and supply an integrable family of actual tempered traces with the indicated slot convention.

The reduction asks to obtain the normalized pairing of `TemperedTraceInputs` from these three assertions. Its geometric purpose is to use the same quotient \(A\backslash G\) at nearby points, then compare at each point with the full stabilizer quotient and discriminant normalization of §§4.1–4.2, pp. 102–104. This leaves room for independently chosen stabilizer measures in `EllipticPairing`.
