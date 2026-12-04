# Covered intersections for an arbitrary orbit

Module `Langlands.Covering.KazhdanPatterson.KPLeviVanishingOrbit`,
namespace `Langlands.KazhdanPatterson`.

Work in the covered standard Levi \(A=\widetilde M_K\) of a cover of
\(\mathrm{GL}_r(F)\) with the topology of an open local splitting, and use
the relative subgroups \(P=\widetilde P_I\cap A\), \(M=\widetilde M_I\cap A\),
\(L=\widetilde M_J\cap A\) and \(V=\widetilde U_J\cap A\) for
\(I,J\subseteq K\). For \(w\) in `KPLeviMinimalReps I J K`, let
\(a=\texttt{kpLeviRepresentative}\ \sigma\ I\ J\ K\ w\), the lift
`kpPermutationLift σ w` of the permutation matrix of \(w\), and write
\(I_w=\texttt{vanishingRoots}\ I\ J\ w\) and
\(J_w=\texttt{conjugateRoots}\ I_w\ w\).

## Results

- `kpLeviRepresentative_vanishingConjugation`:
  \(\widetilde M_{J_w}=a\widetilde M_{I_w}a^{-1}\).
- `kpLeviRepresentative_vanishingLevi_iff`:
  \(\widetilde M_{I_w}=\widetilde M_I\cap a^{-1}\widetilde M_Ja\).
- `kpLeviRepresentative_vanishingParabolic_iff`: an element \(l\in L\)
  lies in \(\widetilde P_{J_w}\) iff \(a^{-1}la\in P\); that is, the
  orbit's target intersection \(L\cap aPa^{-1}\) is the standard parabolic
  of \(\widetilde M_J\) with roots \(J_w\), inside \(A\).
- `kpLeviRepresentative_conj_vanishingRadical`: \(a\) conjugates the
  radical \(\widetilde U_{I_w}\cap M\) into \(V\).
- `kpLeviRepresentative_vanishing_projection_mem`: if \(p\in P\) and
  \(apa^{-1}\in V\), the Levi component of \(p\) in \(M\) lies in
  \(\widetilde U_{I_w}\cap M\).
- `kpLeviRepresentative_conj_conjugateVanishingRoots`: \(a^{-1}\) conjugates
  \(\widetilde U_{J_w}\cap L\) into \(\widetilde U_I\cap A\).

## Proof

Levi and parabolic membership in the cover is membership of the projection
to \(\mathrm{GL}_r(F)\), and the projection of \(a\) is the permutation
matrix of \(w\), so these statements follow from
`Langlands.Covering.KazhdanPatterson.KPLeviVanishingGeometry`. The radicals
\(\widetilde U_B\) are the canonical lifts of \(U_B\), and
`conj_mem_kpStandardUnipotent` shows that conjugating a canonical lift by
any element gives the canonical lift of the conjugate whenever the
conjugate lies in a standard radical. For the Levi component of \(p\in P\)
with \(apa^{-1}\in V\): the element \(p\) itself lies in
\(\widetilde U_{I_w}\), by the linear statement
`conj_mem_vanishingRoots_unipotent_of_unipotent`; its radical part lies in
\(\widetilde U_I\subseteq\widetilde U_{I_w}\) (`kpStandardUnipotent_anti`);
hence so does its Levi component.
