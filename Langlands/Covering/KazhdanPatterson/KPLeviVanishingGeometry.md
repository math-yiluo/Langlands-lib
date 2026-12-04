# Levi and parabolic intersections for a minimal permutation

Module `Langlands.Covering.KazhdanPatterson.KPLeviVanishingGeometry`,
namespace `Langlands.KazhdanPatterson`.

Let \(w\) be a minimal representative of \(W_J\backslash W/W_I\)
(`IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w`: \(w\)
increases on every \(I\)-block and \(w^{-1}\) on every \(J\)-block). Write
\(I_w=\texttt{vanishingRoots}\ I\ J\ w\), the roots of \(I\) whose two
coordinates \(w\) sends into one \(J\)-block, and
\(J_w=\texttt{conjugateRoots}\ I_w\ w\). The blocks of \(I_w\) are the
intersections of the \(I\)-blocks with the preimages of the \(J\)-blocks.
These are the Levi subgroups \(M'=M\cap w^{-1}(N)\) and
\(N'=w(M)\cap N\) of Bernstein–Zelevinsky, Lemma 2.11 and §2.12, printed
p. 448 (PDF p. 9) (literature ID `bernstein-zelevinsky-1977-induced-i`).

## Results

All matrices are in \(\mathrm{GL}_r(R)\) for a commutative ring \(R\), and
\(\dot w\) is `permutation r R w`.

- `kpBlock_vanishingRoots_of_eq`, `kpBlock_vanishingRoots_iff`: two
  coordinates lie in one \(I_w\)-block exactly when they lie in one
  \(I\)-block and \(w\) sends them into one \(J\)-block (the converse
  direction uses minimality).
- `isMinimalRepresentative_vanishingRoots`: \(w\) is also minimal for
  \(W_J\backslash W/W_{I_w}\).
- `blocksInto_vanishingRoots`, `conjugateRoots_vanishingRoots_subset`:
  \(w\) carries \(I_w\)-blocks into \(J\)-blocks, so \(J_w\subseteq J\).
- `mem_vanishingRoots_levi_iff`:
  \(M_{I_w}=M_I\cap\dot w^{-1}M_J\dot w\).
- `conj_mem_parabolic_iff_of_levi_vanishingRoots`: for \(g\in M_J\),
  \(\dot w^{-1}g\dot w\in P_I\) iff \(g\in P_{J_w}\).
- `conj_mem_vanishingRoots_unipotent_of_unipotent`: if \(u\in U_J\) and
  \(\dot w^{-1}u\dot w\in P_I\), then \(\dot w^{-1}u\dot w\in U_{I_w}\).
- `conj_mem_unipotent_of_conjugateRoots_vanishingRoots`: if
  \(g\in U_{J_w}\cap M_J\), then \(\dot w^{-1}g\dot w\in U_I\).

## Proof

All statements are entrywise. The block comparison follows from the chain
criterion `kpBlock_eq_iff_of_le` and from the fact that a minimal \(w\)
preserves order inside each \(I\)-block, so that the image of an interval of
one \(I\)-block between two coordinates of one \(J\)-block stays in that
\(J\)-block. The Levi, parabolic and radical memberships then compare the
zero patterns of \(g\) and of \(\dot w^{-1}g\dot w\), whose \((a,b)\) entry is
\(g_{w(a),w(b)}\). The parabolic statement reduces, through
`conj_mem_parabolic_iff_of_levi` for the minimal \(w\) and the roots
\(I_w\), to the equality \(P_I\cap\dot w^{-1}M_J\dot w=P_{I_w}\cap
\dot w^{-1}M_J\dot w\).
