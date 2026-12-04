# Endomorphisms of block-case principal series of covered standard Levis

The module `Langlands.Covering.KazhdanPatterson.KPBlockCaseEndomorphism` concerns a central
cover \(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\). Here \(F\) is a
nonarchimedean local field with \(n\ne0\) in \(F\), and \(\widetilde G\) carries the topology
of a local splitting \(D\). The torus law is the Kazhdan–Patterson law
\(\sigma(\operatorname{diag}t,\operatorname{diag}u)=\operatorname{torusPairing}(H,c)(t,u)\),
where \(H\) is a skew symbol whose radical consists of the \(n\)-th powers, and
\(\varepsilon\) is a faithful character of \(\mu_n(F)\). For a set \(I\) of simple roots,
\(\widetilde M_I\) is the covered standard Levi, \(i^K_I\) is `kpLeviInduction`, and
\(r^K_I\) is `kpLeviJacquet`.

## Main theorem

`kpBlockCase_rank_le_one`. Let \(L\) be a set of simple roots and \(\tau\) a nonzero
finite-dimensional smooth representation of the covered torus \(\widetilde M_\varnothing\).
Assume:

- a coefficient \(a\in\mu_n(F)\) acts on \(\tau\) by \(\varepsilon(a)\);
- each power section \(s(\operatorname{diag}(d^n))\) acts on \(\tau\) by \(\chi(d)\), for a
  character \(\chi\) of \((F^\times)^r\);
- \(\chi(d\circ w)=\chi(d)\) for every permutation \(w\) preserving the \(L\)-blocks
  (`Geometric.blockWeyl (kpRootShape r L)`);
- \(\chi\) is trivial on the coroot `kpRootDiagonal (rootLow t) (rootHigh t)` of every
  \(t\in L\);
- for every such \(w\), the conjugate of \(\tau\) by the lift `kpPermutationLift σ w`
  (`conjugationFunctor`) is isomorphic to \(\tau\);
- the intertwiners \(\tau\to\tau\) form a space of rank at most one.

Then the intertwiners \(i^L_\varnothing\tau\to i^L_\varnothing\tau\) form a space of rank at
most one.

The proof is an induction on \(L\) over its largest element
(`Finset.induction_on_max`). For \(L=\varnothing\), `kpBlockCase_rank_le_one_empty`
identifies \(i^\varnothing_\varnothing\tau\) with \(\tau\) by the Library's
`leviFullInductionIso` and `conjugationFunctorOneIso`. For the inductive step, the largest
element \(t_0\) of \(L\) is the last root of its \(L\)-block. Every hypothesis restricts from
\(L\) to \(L\setminus\{t_0\}\), because a permutation preserving the smaller blocks preserves
the larger ones (`kpBlock_eq_of_subset`).

## The inductive step

`kpBlockCase_rank_le_one_of_erase`. Let \(t_0\in L\) be the last root of its \(L\)-block and
\(J=L\setminus\{t_0\}\). Assume the hypotheses above, with triviality on the coroot of
\(t_0\) only, and assume the intertwiners of \(S=i^J_\varnothing\tau\) to itself have rank
at most one. Then the same holds for \(X=i^L_\varnothing\tau\).

1. Induction in stages (`kpLeviParabolicStages`) gives \(X\cong i^L_J S\). Frobenius
   reciprocity (`kpLeviInductionHomEquiv`) then identifies the intertwiners
   \(X\to X\) with the intertwiners \(A\to S\), where \(A=r^L_J X\).
2. Fix a uniformizer \(\eta\) (`exists_uniformizer_unit`). Let \(d\) be the tuple equal to
   \(\eta\) on the \(J\)-block of `rootLow t₀` and \(1\) elsewhere. It is constant on the
   \(J\)-blocks, and \(d_{t_0}/d_{t_0+1}=\eta\). `kpBlock_adjacent_grades` (module
   `KPBlockKeyStep`) gives a filtration \(F_0\le\dots\le F_m\) of \(A\). Every graded piece
   is isomorphic to \(i^J_B({}^{g}\tau)\) with \(B=\) `conjugateRoots ∅ w` \(=\varnothing\).
   For every scalar \(c\) and \(j+2\le m\), some \(x\in F_{j+2}\) satisfies
   \(z x-cx\notin F_j\), where \(z=s(\operatorname{diag}(d^n))\).
3. `sectionMap_diagonalUnits_pow_commute`: \(z\) commutes with \(\widetilde M_J\). Indeed,
   \(\operatorname{diag}(d)\) commutes with the block-diagonal matrices of \(M_J\)
   (`diagonalUnits_commute_of_mem_kpLevi`), so the commutator \(a\) of
   \(y=s(\operatorname{diag}d)\) with \(x\in\widetilde M_J\) lies in \(\mu_n(F)\). It is
   central with \(a^n=1\), so \(y^n\) commutes with \(x\) (`commute_pow_of_mul_eq`).
   Finally \(z\) differs from \(y^n\) by a central coefficient (`sectionMap_pow`).
4. `kpLeviInduction_apply_of_commute`: an element of the inducing Levi that commutes with
   the ambient Levi and acts by a scalar on the inducing representation acts by the same
   scalar on the normalized induction. Its half modulus is \(1\)
   (`closedHalfCharacter_eq_one_of_mem_center`). Hence \(z\) acts on \(S\) by
   \(\kappa=\chi(d)\).
5. Every graded piece is isomorphic to \(S\). After substituting \(B=\varnothing\),
   `nonempty_kpLeviInduction_conj_iso` maps the isomorphism \({}^{g}\tau\cong\tau\) through
   \(i^J_\varnothing\). Each such \(w\) lies in the Weyl group of \(L\) by the definition of
   `KPLeviMinimalReps`. So \(z\) acts on each graded piece by \(\kappa\), and
   \(N=z-\kappa\) maps \(F_{j+1}\) into \(F_j\). Every intertwiner \(A\to S\) kills the image
   of \(N\).
6. `Filtration.CentralDifferenceChain.rank_intertwiningMap_le_of_chain` bounds the rank of
   the intertwiners \(A\to S\) by that of the intertwiners from the top graded piece
   \(\cong S\) to \(S\), which is at most one. If \(m=0\), the space of intertwiners
   \(A\to S\) has rank zero (`ObjectRepFiltration.rank_intertwiningMap_le_sum`).

## Supporting declarations

- `pow_mul_eq_of_mul_eq`, `commute_pow_of_mul_eq`: if \(yx=axy\) with \(a\) central, then
  \(y^kx=a^kxy^k\). If moreover \(a^k=1\), then \(y^k\) commutes with \(x\).
- `leviNormalizedInduction_apply_of_commute`: the generic form of step 4 for
  `Aubert.General.leviNormalizedInductionFunctor`. Right translation by \(z\) equals left
  translation by \(z\) on the ambient Levi. Normalized covariance contributes the half
  modulus, which is \(1\) at a central element, times the inducing action.
- `exists_smul_of_rank_le_one`, `rank_le_one_of_forall_smul`: the endomorphisms of a
  representation have rank at most one exactly when every endomorphism is a scalar.
- `intertwiningMapCongrRight`: postcomposition with an equivariant linear equivalence, as a
  linear equivalence of intertwiner spaces.

## Provenance

This is the repeated-character (block) case of the computation of the commuting algebra of
a principal series. The argument follows the Bernstein–Zelevinsky support filtration of
the Jacquet module along the chain of orbits of a maximal parabolic. Since \(z\) acts on every
graded piece by the same scalar \(\kappa\), the operator \(N=A(z)-\kappa\) lowers the
filtration by one step. The adjacent-grade theorem supplies, for each pair of consecutive
pieces, a nonzero map induced by \(N\) from a piece to its predecessor. Through the
identifications of both pieces with \(S\), such a map is a nonzero scalar, hence an
isomorphism. The chain theorem then puts the penultimate step in the image of \(N\), so every
intertwiner to \(S\) factors through the top quotient. The argument is derived from the
Library's induction in stages, Frobenius reciprocity and endpoint isomorphisms, and from the
modules `CentralDifferenceChain` and `KPBlockKeyStep`.
