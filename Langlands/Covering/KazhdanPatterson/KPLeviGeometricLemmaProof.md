# Geometric lemma inside a covered standard Levi

`Langlands.KazhdanPatterson.kpLeviGeometricLemma` proves
`Langlands.KazhdanPatterson.KPLeviGeometricLemmaStatement` at universe
`u`. For an arbitrary smooth complex representation \(\rho\) of
\(\widetilde M_I\), it constructs an actual finite filtration of
\(r^K_J(i^K_I\rho)\) with grades indexed by `KPLeviMinimalReps I J K` and
identifies each grade at the object \(\rho\). The ambient group is the
covered standard Levi \(\widetilde M_K\) with the topology from the given
open local splitting; the coefficient extension is by the \(n\)-th roots of
unity with \((n:F)\ne 0\).

## Proof

Set \(P=\widetilde P_I\cap\widetilde M_K\) and \(Q=\widetilde P_J\cap
\widetilde M_K\) with their relative Levi and radical decompositions.
`exists_kpLevi_orderedDoubleCosets` orders the double cosets
\(P\backslash\widetilde M_K/Q\), parametrized by the inverse lifts of the
minimal permutations \(w\) of \(W_J\backslash W_K/W_I\) through a bijection
`e : Fin m ≃ KPLeviMinimalReps I J K`, so that the initial unions of orbits
are open. Evaluate `jacquetSupportFiltration` at the pullback of \(\rho\) to
the source Levi inside \(\widetilde M_K\), and pull the filtration back along
the inverse identification of the target Levi with \(\widetilde M_J\);
`ObjectRepFiltration.compGradedEquiv` identifies its grades with the
pullbacks of the original grades.

For the index of \(w\), take \(I_w=\texttt{vanishingRoots}\ I\ J\ w\),
\(J_w=\texttt{conjugateRoots}\ I_w\ w\) and
\(g=\texttt{kpPermutationLift}\ \sigma\ w\). Then \(g\in\widetilde M_K\)
projects to the permutation matrix of \(w\),
\(\widetilde M_{I_w}=\widetilde M_I\cap g^{-1}\widetilde M_Jg\)
(`kpLeviRepresentative_vanishingLevi_iff`) and
\(\widetilde M_{J_w}=g\widetilde M_{I_w}g^{-1}\)
(`kpLeviRepresentative_vanishingConjugation`). The grade is identified by
`nonempty_jacquetSupportFiltration_graded_jacquet_iso` with the target
parabolic \(R\) of roots \(J_w\) in \(\widetilde M_J\), the radical
\(N'=\widetilde U_{I_w}\cap\widetilde M_I\) and Levi
\(\widetilde M_{I_w}\) of the standard parabolic of \(\widetilde M_I\) with
roots \(I_w\), and the hypotheses supplied by
`Langlands.Covering.KazhdanPatterson.KPLeviVanishingOrbit`,
`kpLeviRepresentative_projection_mem`, `kpLevi_nestedParabolic_compactQuotient`
and `kpLevi_vanishingModulusBalance`. `kpLevi_vanishingInductionIso`
rewrites the resulting normalized induction of a normalized Jacquet module
as \(i^J_{J_w}({}^g(r^I_{I_w}\rho))\).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over a
  non-archimedean local field*, §5.5, Proposition 5.7, printed p. 1071
  (PDF p. 31). Literature ID `kaplan-lapid-zou-2023-classification`.
  SHA-256 `5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, §§2.11–2.12, printed p. 448 (PDF p. 9), and
  §§5.1–5.4, printed pp. 459–461 (PDF pp. 20–22).
  Literature ID `bernstein-zelevinsky-1977-induced-i`.
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, §3, printed p. 4369
  (PDF p. 8), on the geometric lemma and conjugation by lifts.
  Literature ID `kaplan-szpruch-2023-central-extensions`.
  SHA-256 `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
