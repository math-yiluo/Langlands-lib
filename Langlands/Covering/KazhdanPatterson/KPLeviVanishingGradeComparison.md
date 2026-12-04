# Comparison of arbitrary orbit grades with covered Levi functors

Module `Langlands.Covering.KazhdanPatterson.KPLeviVanishingGradeComparison`,
namespace `Langlands.KazhdanPatterson`.

Notation as in `Langlands.Covering.KazhdanPatterson.KPLeviVanishingOrbit`:
\(A=\widetilde M_K\), \(M=\widetilde M_I\cap A\), \(L=\widetilde M_J\cap A\),
\(w\) in `KPLeviMinimalReps I J K` with lift \(a\),
\(I_w=\texttt{vanishingRoots}\ I\ J\ w\),
\(J_w=\texttt{conjugateRoots}\ I_w\ w\).

## Results

- `kpLeviVanishingLeviEquiv`: the topological group isomorphism from the
  Levi \(\widetilde M_{J_w}\cap L\) of the orbit's target parabolic onto
  \(\widetilde M_{I_w}\cap M\), given by inverse conjugation by \(a\);
  `kpLeviVanishingLeviEquiv_val` records its value.
- `kpLevi_sourceNestedSemidirectDecomposition`: for \(B\subseteq I\), the
  standard parabolic of \(\widetilde M_I\) with roots \(B\), as a subgroup of
  \(M\), is the semidirect product of \(\widetilde M_B\cap M\) and
  \(\widetilde U_B\cap M\).
- `kpLevi_sourceNestedRadical_isClosed`,
  `kpLevi_sourceNestedRadical_isLimitOfCompactSubgroups`: the radical
  \(\widetilde U_B\cap M\) is closed in \(M\) and a limit of compact
  subgroups.
- `kpLevi_vanishingInductionIso`: transported out of the ambient Levi, the
  normalized induction from the orbit's target parabolic of the pullback
  along `kpLeviVanishingLeviEquiv` of the normalized Jacquet module along
  \(\widetilde U_{I_w}\cap M\) of the pullback of \(\rho\) to \(M\) is
  isomorphic to
  \(i^J_{J_w}\bigl({}^{g}(r^I_{I_w}\rho)\bigr)\), that is
  `(kpLeviInduction σ D hn _).obj ((conjugationFunctor g _).obj
  ((kpLeviJacquet σ D hn _).obj ρ))` with
  \(g=\texttt{kpPermutationLift}\ \sigma\ w\).

## Proof

The equivalence is the composite of the identifications of
\(\widetilde M_{J_w}\cap L\) with \(\widetilde M_{J_w}\), of conjugation by
\(g\) (`conjugationEquiv` with `kpLeviRepresentative_vanishingConjugation`),
and of \(\widetilde M_{I_w}\) with \(\widetilde M_{I_w}\cap M\). The
isomorphism of functors' values combines `GroupTransport.inductionIsoApp`
for the identification of \(L\) with \(\widetilde M_J\), and
`GroupTransport.jacquetIsoApp` for the identification of \(M\) with
\(\widetilde M_I\); the two remaining pullbacks are along maps with the same
underlying conjugation, so the last isomorphism is the identity on vectors.
