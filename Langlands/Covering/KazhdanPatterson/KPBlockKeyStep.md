# Adjacent support grades in the block case

The module `Langlands.Covering.KazhdanPatterson.KPBlockKeyStep` concerns a central cover
\(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) over a nonarchimedean local field,
with \(n\ne0\) in \(F\), the topology of a local splitting \(D\), and the Kazhdan–Patterson
torus law \(\sigma(\operatorname{diag}t,\operatorname{diag}u)=\operatorname{torusPairing}(H,c)(t,u)\)
for a skew symbol \(H\) whose radical is the \(n\)-th powers, and a faithful character
\(\varepsilon\) of \(\mu_n(F)\).

## Main theorem

`kpBlock_adjacent_grades`. Let \(L\) be a set of simple roots, \(t_0\in L\) the last
root of its \(L\)-block, and \(J=L\setminus\{t_0\}\). Let \(\tau\) be a nonzero
finite-dimensional smooth representation of the covered torus on which a coefficient
\(a\) acts by \(\varepsilon(a)\) and each power section \(s(\operatorname{diag}(d^n))\)
acts by \(\chi(d)\), for a character \(\chi\) of \((F^\times)^r\) with
\(\chi(d\circ w)=\chi(d)\) for every \(w\) preserving the \(L\)-blocks and trivial on
the coroot of \(t_0\). Let \(\eta\) be a uniformizer and \(d\) a tuple with
\(d_{t_0}/d_{t_0+1}=\eta\) (the coordinates of \(t_0\)). Then the normalized Jacquet
module \(r^L_J\,i^L_\varnothing\,\tau\)
(`kpLeviJacquet` of `kpLeviInduction`) has a filtration \(F_0\le\dots\le F_m\) with

1. every graded piece isomorphic to `kpLeviInduction` from the covered Levi of
   `conjugateRoots ∅ w` to \(\widetilde M_J\) of the conjugate
   \({}^{g}\tau\) (`conjugationFunctor`), for some \(w\) in `KPLeviMinimalReps ∅ J L`,
   that is, a minimal representative of \(W_J\backslash W_L/W_\varnothing\) (\(w^{-1}\)
   increasing on the \(J\)-blocks), with lift \(g\) (`kpPermutationLift`);
2. for every scalar \(c\) and every \(j\) with \(j+2\le m\), some
   \(x\in F_{j+2}\) with \(s(\operatorname{diag}(d^n))x-cx\notin F_j\).

## Proof

The filtration is the support filtration (`jacquetSupportFiltration`) along the chain
`exists_kpLevi_chainOrderedDoubleCosets` of `KPMaximalChainOrbits`, pulled back to
\(\widetilde M_J\). The graded pieces follow from the surviving-orbit identification
`nonempty_jacquetSupportFiltration_graded_normalizedInduction_iso` with the covered Levi
data of `KPLeviCuspidalGradeComparison`, exactly as in `kpLeviCuspidalGeometricLemma`
(for \(I=\varnothing\) every orbit survives); `graded_normalizedInduction_iso_of_representative'`
names the orbit representative by an equation.

For the second statement, let \(p\) and \(p+1\) be the positions of the orbits \(j\) and
\(j+1\). `exists_kpLevi_adjacentOrbit` gives a
\((\widetilde B_L,\widetilde P_{\{t_0\}}\cap\widetilde M_L)\)-orbit \(O\) inside the
\((j+2)\)-nd initial union and disjoint from the \(j\)-th. The generic theorem
`Aubert.General.exists_not_mem_step_of_not_relation` then reduces the claim to: the
power section does not act by a scalar, modulo the relations of the radical, on the
normalized coinvariants of the orbit piece of \(O\). Its hypotheses are supplied by
`exists_mul_of_semidirect` and `parabolicInverseHalfCharacter_eq_one`.
`orbitPiece_normalizedInduction_iso_of_representative` (the Library's
`nonempty_orbitPiece_normalizedInduction_iso` with the representative named by an
equation) and `kpLevi_survivorInductionIso` identify these coinvariants with
\(i^{\{t_0\}}_{B}\,({}^{g}\tau)\), \(B=\) `conjugateRoots ∅ w` \(=\varnothing\). Scalar
actions modulo relations transfer along isomorphisms
(`exists_sub_mem_relations_of_iso`) and pullbacks along group equivalences
(`relations_le_relations_comp`).

The rank-one input is `kpRankOne_conj_not_relation`: after substituting
\(B=\varnothing\), the conjugate \({}^{g}\tau\) satisfies the hypotheses of
`kpRankOne_not_relation`, because \(g\) fixes the central coefficients and conjugates
\(s(\operatorname{diag}(d^n))\) to \(s(\operatorname{diag}((d\circ w)^n))\)
(`conj_sectionMap_diagonalUnits_pow`, from `centerCongr_torusPermutationConj_kpTorusPowerSection`)
and \(\chi\) is \(w\)-invariant. `kpRankOne_not_relation` is the relation form of
`kpRankOne_jacquet_not_scalar` (module `KPRankOneJacquetNonsplit`): a scalar action
modulo relations gives a scalar action on the Jacquet module
(`leviNormalizedJacquet_scalar_of_relation`).

## Provenance

This is the step of the Bernstein–Zelevinsky support-filtration argument that links
consecutive grades of \(r^L_J i^L_\varnothing\tau\) when all grades have the same central
character. The theorem itself concerns the action of \(s(\operatorname{diag}(d^n))\) minus a
scalar, for any \(d\) with the stated ratio. To use \(s(\operatorname{diag}(d^n))-c\) as an
intertwiner of \(\widetilde M_J\)-representations one also needs
\(s(\operatorname{diag}(d^n))\) to lie in the centre of \(\widetilde M_J\), for instance when
\(d\) is constant on the \(J\)-blocks (module `KPBlockCaseEndomorphism`). The result is
derived from the modules named above and the rank-one non-splitting of the genuine principal
series of the covered \(\mathrm{GL}_2\)-Levi.
