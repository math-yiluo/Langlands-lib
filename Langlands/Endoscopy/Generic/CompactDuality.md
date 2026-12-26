# Inverse Whittaker functionals on the smooth dual

`CompactDualityStatement` is a derived criterion for the individual
multiplicity bound in the regular character argument of AGIKMS, *Local
Intertwining Relations and Co-tempered A-packets of Classical Groups*,
Appendix D.3. It combines the compact approximations used to evaluate
regular coefficients with the generalized coefficient kernel criterion.

Let \(G\) be a Hausdorff locally compact totally disconnected group with
its Borel measurable structure and a regular Haar measure invariant also
under right translations. Let \(U\) be a subgroup, \(\chi:U\to\mathbb C^\times\)
a character and \(\rho\) a smooth complex representation. Suppose a sequence
of compact types approximates \((U,\chi)\) and satisfies the intermediate
factorization and consecutive convolution conditions of `CompactType.Stable`.

1. If \(\rho\) admits a nonzero \((U,\chi)\)-functional, its smooth
   contragredient admits a nonzero \((U,\chi^{-1})\)-functional.
2. Suppose in addition that \(\rho\) is admissible and irreducible and
   `WhittakerSymmetry` holds. For any nonzero \((U,\chi)\)-functional,
   each other such functional is a unique scalar multiple of it.

The symmetry hypothesis requires a measure preserving involutive
anti-automorphism fixing every distribution \(T\) with
\[
 T\bigl(x\mapsto f(a^{-1}xb)\bigr)=\chi(a)\chi(b)^{-1}T(f)
 \qquad(a,b\in U).
\]
It is independent of the representation. Only the second assertion uses it.
