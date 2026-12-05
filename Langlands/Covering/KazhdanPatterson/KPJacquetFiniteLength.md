# Finite length of induced representations and Jacquet modules of covered Levis

Let \(F\) be a nonarchimedean local field, \(n\) an integer that is nonzero in \(F\), and
\(\widetilde{\mathrm{GL}}_r(F)\) the central extension of \(\mathrm{GL}_r(F)\) by the \(n\)-th
roots of unity given by a central two-cocycle `σ`, with local split data `D`. For root sets
\(I \subseteq K\), write \(\widetilde M_I\) = `kpStandardLevi σ I`, \(i^K_I\) =
`kpLeviInduction σ D hn hIK` for normalized parabolic induction from \(\widetilde M_I\) to
\(\widetilde M_K\), and \(r^K_I\) = `kpLeviJacquet σ D hn hIK` for the normalized Jacquet functor.

The module proves the finiteness statements of Bernstein and Zelevinsky (*Induced representations
of reductive p-adic groups. I*, Ann. Sci. École Norm. Sup. 10 (1977), 2.8 and its corollaries)
for these covers in the form needed later: induction of irreducible representations and Jacquet
modules of irreducible representations have finite length.

## Results

- `kpLeviInduction_hasFiniteLength_of_isIrreducible σ D hn hIK ρ hρ`: for \(I \subseteq K\) and
  an irreducible representation \(\rho\) of \(\widetilde M_I\), the induced representation
  \(i^K_I \rho\) has finite length. This extends `kpLeviInduction_univ_hasFiniteLength` (the case
  \(K\) = all simple roots) to arbitrary \(K\).
- `kpLeviJacquet_kpLeviInduction_hasFiniteLength σ D hn hIK hJK ρ hρ hcusp`: for
  \(I, J \subseteq K\) and an irreducible cuspidal representation \(\rho\) of \(\widetilde M_I\)
  (`IsKPStandardCuspidal`), the Jacquet module \(r^K_J(i^K_I \rho)\) has finite length.
  `kpLeviJacquet_kpLeviInduction_hasFiniteLength_of_card_eq` in the Library is the special case
  \(|J| = |I|\).
- `kpLeviJacquet_hasFiniteLength_of_isIrreducible σ D hn hJK τ hτ`: for \(J \subseteq K\) and an
  irreducible representation \(\tau\) of \(\widetilde M_K\), the Jacquet module \(r^K_J \tau\)
  has finite length.
- `kpNormalizedJacquet_hasFiniteLength_of_isIrreducible σ D hn ε S π hπ`: for a block shape
  \(S\) of \(r\) and an irreducible genuine representation \(\pi\) of the cover, the normalized
  Jacquet module `kpNormalizedJacquet σ D hn ε S` of \(\pi\) along the parabolic of \(S\) has
  finite length.

## Proofs

*Induction.* By the cuspidal theory of the covered Levi \(\widetilde M_I\) (`kpLeviCuspidalTheory`,
part 1), \(\rho\) embeds in \(i^I_{I'} \rho'\) for an irreducible cuspidal \(\rho'\) of a covered
Levi \(\widetilde M_{I'}\), \(I' \subseteq I\). Induction in stages (`kpLeviParabolicStages`)
identifies \(i^K_I i^I_{I'} \rho'\) with \(i^K_{I'} \rho'\), which has finite length by part 2 of
the cuspidal theory of \(\widetilde M_K\). Induction is exact, so \(i^K_I \rho\) embeds in this
finite-length representation and has finite length.

*Jacquet modules of cuspidal inductions.* The cuspidal geometric lemma
(`kpLeviCuspidalGeometricLemma`) gives a finite filtration of \(r^K_J(i^K_I \rho)\) whose grades
are zero, isomorphic to a conjugate \({}^g\rho\) (irreducible, so of length at most one), or
isomorphic to \(i^J_{J'}({}^g\rho)\) for a covered Levi \(\widetilde M_{J'}\), \(J' \subset J\),
and a conjugate \({}^g\rho\), which is irreducible. The last kind has finite length by the first
result. The length is additive along the filtration (`repLength_eq_sum_of_filtration`), so the
total length is finite.

*Jacquet modules of irreducible representations.* By part 1 of the cuspidal theory of
\(\widetilde M_K\), \(\tau\) embeds in some \(i^K_I \rho\) with \(\rho\) irreducible and cuspidal.
The Jacquet functor is exact, so \(r^K_J \tau\) embeds in \(r^K_J(i^K_I \rho)\), which has finite
length by the previous result.

*Block shapes.* For the root set \(I\) attached to \(S\) (`BlockShape.leviRootSubsetEquiv`,
`kpRootShape_leviRootSubsetEquiv`), the comparison `kpNormalizedJacquetShapeIso` identifies the
pullback of the block-shape Jacquet module of \(\pi\) with \(r^{\mathrm{all}}_I\) of the pullback
of \(\pi\) to the covered Levi of all simple roots. Pullback along a topological group isomorphism
preserves irreducibility (`isIrreducible_comp_continuousMulEquiv_iff`) and finite length
(`FiniteLengthAssembly.finiteLength_comp_surjective_iff`), so the previous result applies.
