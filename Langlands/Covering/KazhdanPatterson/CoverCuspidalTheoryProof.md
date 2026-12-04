# The basic cuspidal theory of covered standard Levis of GL_r

`Langlands.KazhdanPatterson.kpLeviCuspidalTheory` proves
`KPLeviCuspidalTheoryStatement.{u}` for smooth complex representations
inside every covered standard Levi \(\widetilde M_K\) of
\(\mathrm{GL}_r(F)\). The field, rank, degree, central cocycle and open
local splitting are those quantified by
[CoverCuspidalTheoryStatements](CoverCuspidalTheoryStatements.md).
Write \(i^K_I\) and \(r^K_I\) for the normalized induction and Jacquet
functors for \(I\subseteq K\).

## Proof

The theorem applies `kpLeviCuspidalTheory_of_inputs` from
[CoverCuspidalTheoryReduction](CoverCuspidalTheoryReduction.md) to
`kpLeviParabolicGeometry`, `kpLeviParabolicStages`,
`kpLeviCuspidalGeometricLemma` and `kpLeviCuspidalSplitting`.
These give the parabolic geometry, transitivity, geometric filtration
and cuspidal splitting for the same covered standard family.

1. For an irreducible representation \(\tau\) of \(\widetilde M_K\),
   choose a minimal nonzero \(r^K_I\tau\). Transitivity gives its
   cuspidality. Compactness of the parabolic quotient gives finite
   generation, so this Jacquet module has an irreducible cuspidal
   quotient \(\rho\). First adjointness gives an embedding
   \(\tau\hookrightarrow i^K_I\rho\).
2. For irreducible cuspidal \(\rho\), the geometric filtration gives
   finite length of \(r^K_L(i^K_I\rho)\) for every \(L\subseteq K\) with
   \(|L|=|I|\). This finite family of exact Jacquet functors detects
   every irreducible subquotient of \(i^K_I\rho\). The sum of the
   Jacquet lengths bounds the length of \(i^K_I\rho\).
3. If an irreducible representation is a subquotient of two cuspidal
   inductions, take an irreducible cuspidal quotient of one of its
   nonzero Jacquet modules. Exactness makes this quotient a subquotient
   of the corresponding Jacquet module of each induction. Cuspidal
   exclusion and the geometric filtration identify it with a conjugate
   of each inducing representation. Composing the conjugations gives the
   required Weyl associate in \(\widetilde M_K\).
4. For associated inducing data, the geometric filtration realizes the
   conjugate inducing representation as a subquotient of
   \(r^K_{I'}(i^K_I\rho)\). This Jacquet module has finite length since
   \(|I'|=|I|\), and the conjugate is irreducible and cuspidal.
   Cuspidal splitting gives a surjection onto it. First adjointness
   gives the nonzero intertwiner between the inductions.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472.
  Theorems 2.5, 2.8 and 2.9(a), printed pp. 447–448 (PDF pp. 8–9),
  and the proofs of 2.8 and the two implications of 2.9(a) in
  §§2.14–2.15, printed p. 449 (PDF p. 10).
  Literature ID `bernstein-zelevinsky-1977-induced-i`,
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371. Section 3, printed pp. 4368–4369 (PDF pp. 7–8),
  gives the parabolic functor properties for covers and treats the
  geometric lemma, conjugation by lifts and Theorems 2.8 and 2.9.
  Literature ID `kaplan-szpruch-2023-central-extensions`,
  SHA-256 `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
