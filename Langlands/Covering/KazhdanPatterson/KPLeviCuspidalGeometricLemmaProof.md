# Cuspidal geometric lemma inside a covered standard Levi

`Langlands.KazhdanPatterson.kpLeviCuspidalGeometricLemma` proves
`Langlands.KazhdanPatterson.KPLeviCuspidalGeometricLemmaStatement` at universe
`u`. For a smooth complex representation \(\rho\) of \(\widetilde M_I\)
whose proper standard Jacquet modules vanish, it constructs an actual finite
filtration of \(r^K_J(i^K_I\rho)\). The ambient group is the covered
standard Levi \(\widetilde M_K\) with the topology from the given open
local splitting. The coefficient extension is by the \(n\)-th roots of
unity with \((n:F)\ne 0\). The filtration and its graded isomorphisms are
at the object \(\rho\). The intermediate theorem `kpLeviCuspidalGeometricGrades`
indexes the grades by the minimal representatives and identifies every
surviving grade with the induction attached to its specified permutation.
This retains the order of the source blocks sent into each target block.

## Proof

Set \(P=\widetilde P_I\cap\widetilde M_K\), \(Q=\widetilde P_J\cap
\widetilde M_K\), and use the relative Levi and radical decompositions of
these subgroups. The inverse lifts of the minimal permutations in
\(W_J\backslash W_K/W_I\) parametrize \(P\backslash\widetilde M_K/Q\).
`exists_kpLevi_orderedDoubleCosets` orders the orbits so that the initial
unions are open. Evaluate `jacquetSupportFiltration` at the pullback of
\(\rho\) to the source Levi in \(\widetilde M_K\). Pull back the resulting
filtration along the inverse identification of the target Levi with
\(\widetilde M_J\). `ObjectRepFiltration.compGradedEquiv` identifies the
successive quotients with the pullbacks of the original grades.

If a representative \(w\) sends a source block across several target
blocks, `vanishingRoots I J w` is a proper subset of \(I\). The covered
radical for this refinement inside \(\widetilde M_I\) conjugates into the
target radical, and its coinvariants of \(\rho\) vanish by cuspidality.
`subsingleton_jacquetSupportFiltration_graded` applies, using compact
containment of the radical and preservation of the orbit stabilizer by the
target Levi projection.

If \(w\) sends each source block into a target block, the conjugate of
\(\widetilde M_I\) is the standard Levi with roots
\(B=\texttt{conjugateRoots}\ I\ w\subseteq J\), with \(|B|=|I|\).
The intersection in the target Levi is the standard parabolic for \(B\).
`kpLevi_survivorModulusBalance` supplies the character identity for the
surviving orbit comparison. The normalized grade is then
\(i^J_B({}^{g}\rho)\), with \(g=\texttt{kpPermutationLift}\ \sigma\ w\),
by `kpLevi_survivorInductionIso`. The set `full` selects \(B=J\) among
these indices. `kpLeviInduction_conjugation_full_iso` uses evaluation at
the identity via `leviFullInductionIso` to give the conjugate itself.

If \(g_j^{-1}g_{j'}\) belongs to \(\widetilde M_I\), the inverse lifts
define the same parabolic double coset, so the two indices agree. For
exhaustion, project an arbitrary permutation lift \(h\) conjugating
\(\widetilde M_I\) onto \(\widetilde M_J\). The double-coset classification
places its permutation \(v\) in \(W_J w W_I\) for the corresponding
minimal \(w\). `conj_levi_of_weyl` shows that \(w\) also conjugates the
linear Levis and that the matrix of \(w^{-1}v\) lies in \(M_I\).
This makes \(w\) a full index and puts \(g_j^{-1}h\) in the full
preimage \(\widetilde M_I\).

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, §§2.11–2.13, printed pp. 448–449
  (PDF pp. 9–10), §§5.1–5.4, printed pp. 459–461 (PDF pp. 20–22),
  and §§6.3–6.4, printed pp. 468–469 (PDF pp. 29–30).
  Literature ID `bernstein-zelevinsky-1977-induced-i`.
  SHA-256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, §2, printed p. 4365
  (PDF p. 4), on the projection and unipotent splittings, and §3,
  printed p. 4369 (PDF p. 8), on the geometric lemma and conjugation
  by lifts. Literature ID `kaplan-szpruch-2023-central-extensions`.
  SHA-256 `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
