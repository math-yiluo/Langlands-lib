# Absolute convergence of the exceptional intertwining and Jacquet integrals over \(\mathbb C\)

This module proves the two convergence assertions of `KPComplexExceptionalWhittakerStatement`
(Kazhdan–Patterson, *Metaplectic forms*, Theorems I.6.4(c) and I.6.5(c), complex case). They hold
for continuous characters \(\chi_0,\dots,\chi_m\) of \(\mathbb C^\times\) satisfying
`IsKPComplexExceptional m n` with \(0<n\), and for every Haar measure \(\mu\) on the upper unipotent
group \(N\) of \(\mathrm{GL}_{m+1}(\mathbb C)\) with its Borel structure. Let
\(w=\) `permutation (m + 1) ℂ Fin.revPerm`.

- `lebesgueHaar` is Lebesgue measure on \(\mathbb C\) as an `AdditiveHaarMeasure`.
- `continuous_and_covariance_of_mem`: a vector \(f\) of `principalSeries ℂ (m + 1) χ` is
  continuous and left covariant for the position characters of `exceptionalData m χ hχ`. This
  follows from `principalSeries_eq_exceptionalData`.
- `integrable_longIntertwining_entryHaar`: \(u\mapsto f(w^{-1}ug)\) is integrable for
  `entryHaar lebesgueHaar (m + 1)`. Here \(w^{-1}=\) `weylLong (m + 1) ℂ` (`weylLong_inv`). By
  `isStrictlyDominant_exponent`, the exponents of the characters have strictly decreasing real
  parts. So the Library's convergence theorem `integrable_openCell_of_borelCovariance`
  (the open-cell integral of a continuous Borel-covariant function with strictly dominant
  exponents converges absolutely) applies.
- `integrable_longIntertwining`: the same for every Haar measure \(\mu\). By
  `exists_eq_smul_entryHaar`, \(\mu\) is a positive multiple of `entryHaar lebesgueHaar (m + 1)`.
- `continuous_conj_standardCharacter`: \(u\mapsto\overline{\psi(\sum_i u_{i,i+1})}\) is continuous.
- `integrable_jacquet`: \(u\mapsto\overline{\psi(\sum_i u_{i,i+1})}\,f(w^{-1}u)\) is integrable for every
  Haar measure. It is the integrable function above at \(g=1\) times a continuous function of
  absolute value \(1\) (`Integrable.bdd_mul`).
