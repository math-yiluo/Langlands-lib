# Cuspidal data attached to a grade of the geometric lemma

Let \(F\) be a nonarchimedean local field, \(n\) an integer that is nonzero in \(F\), and
\(\widetilde{\mathrm{GL}}_r(F)\) the central extension of \(\mathrm{GL}_r(F)\) by the \(n\)-th
roots of unity given by a central two-cocycle `σ`, with local split data `D`. For a set \(J\) of
simple roots, \(\widetilde M_J\) = `kpStandardLevi σ J` is the preimage of the standard Levi
subgroup with root set \(J\); \(i^{K}_{J}\) = `kpLeviInduction σ D hn` and \(r^{K}_{J}\) =
`kpLeviJacquet σ D hn` are normalized induction and the normalized Jacquet functor between
\(\widetilde M_J\) and \(\widetilde M_K\) for \(J \subseteq K\).

The geometric lemma of Bernstein and Zelevinsky (*Induced representations of reductive p-adic
groups. I*, Ann. Sci. École Norm. Sup. 10 (1977), §2) filters \(r^{A'}(i^{A}\rho)\) by grades
of the form \(i^{A'}_{J_w}\bigl({}^g r^{A}_{I_w}\rho\bigr)\). Here \(w\) is a minimal
representative for the root shapes of \(A\) and \(A'\), \(I_w \subseteq A\) and
\(J_w \subseteq A'\) are root sets, and \(g\) lies over the permutation matrix \(P_w\) and
conjugates \(\widetilde M_{I_w}\) onto \(\widetilde M_{J_w}\). The module shows that an
irreducible subquotient of such a grade comes from a single cuspidal datum of \(\rho\). This is
the step of the standard argument (Bernstein–Zelevinsky, §2) that bounds the
cuspidal supports met by the grades. The module states it for the covering group and for an
arbitrary irreducible \(\rho\).

## Results

- `IsMinimalRepresentative.kp_mono hw hJ hJ'`: if \(w\) is a minimal representative for the root
  shapes of \(A\) and \(A'\), then it is one for the root shapes of any \(J \subseteq A\) and
  \(J' \subseteq A'\). Indeed, the blocks of a smaller root set lie inside blocks of the larger
  one.
- `BlocksInto.mono_left h hI'`: if \(w\) carries every block of \(I\) into a block of \(J\), it
  does so for every \(I' \subseteq I\).
- `blocksInto_of_kpStandardLevi_conj σ hgw hg`: if \(g\) lies over \(P_w\) and
  \(x \in \widetilde M_{J_w} \iff g^{-1} x g \in \widetilde M_{I_w}\), then \(w\) carries every
  block of \(I_w\) into a block of \(J_w\). The proof lifts \(P_w m P_w^{-1}\), for
  \(m \in M_{I_w}\), to the cover and applies the linear criterion `blocksInto_of_conj_le`.
- `exists_cuspidalData_of_isSubquotient_kpGeometricGrade σ D hn hIw hJw hw g hgw hg ρ τ`: let
  \(\rho\) be an irreducible smooth representation of \(\widetilde M_A\), and let \(\tau\) be an
  irreducible smooth representation of \(\widetilde M_{A'}\) that is a subquotient of
  \(i^{A'}_{J_w}\bigl({}^g r^{A}_{I_w}\rho\bigr)\). Then there are a root set
  \(J_0 \subseteq I_w\) and an irreducible cuspidal representation \(\rho_c\) of
  \(\widetilde M_{J_0}\) (`IsKPStandardCuspidal`) such that
  1. \(\rho\) is a subrepresentation of \(i^{A}_{J_0}\rho_c\);
  2. \(w\) is a minimal representative for the root shapes of \(J_0\) and \(J_w\), and it
     carries every block of \(J_0\) into a block of \(J_w\);
  3. \(\tau\) is a subquotient of \(i^{A'}_{wJ_0}\bigl({}^g\rho_c\bigr)\). Here
     \(wJ_0\) = `conjugateRoots J₀ w`, and \({}^g\rho_c\) is the conjugate of \(\rho_c\) by
     \(g\), a representation of \(\widetilde M_{wJ_0}\) by
     `mem_kpStandardLevi_conjugateRoots_iff`.

## Proof of the main theorem

1. The Jacquet module \(r^{A}_{I_w}\rho\) has finite length
   (`kpLeviJacquet_hasFiniteLength_of_isIrreducible`). Conjugation by \(g\) followed by
   \(i^{A'}_{J_w}\) maps short exact sequences to short exact sequences, since both functors do
   (`Aubert.General.conjugationFunctor_mapsShortExactIntertwiners`,
   `kpLeviInduction_mapsShortExactIntertwiners`). By
   `Classification.SegmentHeadSupport.exists_irreducible_of_isSubquotient_map`, some
   irreducible subquotient \(\nu\) of \(r^{A}_{I_w}\rho\) has \(\tau\) as a subquotient of
   \(i^{A'}_{J_w}({}^g\nu)\).
2. Cuspidal theory in \(\widetilde M_{I_w}\) (`exists_kpLeviCuspidalQuotient_and_embedding`)
   gives \(J_0 \subseteq I_w\), an irreducible cuspidal \(\rho_c\) of \(\widetilde M_{J_0}\), a
   surjection \(r^{I_w}_{J_0}\nu \twoheadrightarrow \rho_c\) and an embedding
   \(\nu \hookrightarrow i^{I_w}_{J_0}\rho_c\).
3. *Statement 1.* By exactness of the Jacquet functor
   (`isSubquotient_kpLeviJacquet_of_isSubquotient`) and transitivity of Jacquet functors
   (`kpLeviParabolicStages`), \(\rho_c\) is a subquotient of \(r^{A}_{J_0}\rho\). This module has
   finite length, so its cuspidal irreducible subquotient \(\rho_c\) is a quotient of it
   (`kpLeviCuspidalSplitting`, part 2). Frobenius reciprocity
   (`exists_kpLeviInduction_hom_ne_zero_of_surjective`) turns the quotient map into a nonzero
   intertwiner \(\rho \to i^{A}_{J_0}\rho_c\). This intertwiner is injective because \(\rho\) is
   irreducible.
4. *Statement 2* follows from `IsMinimalRepresentative.kp_mono`, `blocksInto_of_kpStandardLevi_conj`
   and `BlocksInto.mono_left`.
5. *Statement 3.* Conjugating the embedding \(\nu \hookrightarrow i^{I_w}_{J_0}\rho_c\) by \(g\),
   and composing with the isomorphism
   \({}^g\bigl(i^{I_w}_{J_0}\rho_c\bigr) \cong i^{J_w}_{wJ_0}({}^g\rho_c)\) of
   `kpLeviInductionConjugationIso`, gives an embedding
   \({}^g\nu \hookrightarrow i^{J_w}_{wJ_0}({}^g\rho_c)\). Induction \(i^{A'}_{J_w}\) is exact,
   so it preserves injectivity (`ExactSmoothTransport.map_injective`). With transitivity of
   induction (`kpLeviParabolicStages`) this embeds \(i^{A'}_{J_w}({}^g\nu)\) into
   \(i^{A'}_{wJ_0}({}^g\rho_c)\). Transitivity of subquotients
   (`smoothSubquotientTransitivity`) completes the proof.
