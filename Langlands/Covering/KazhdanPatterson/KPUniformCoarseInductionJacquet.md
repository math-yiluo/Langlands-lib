# The uniform Jacquet module of an induction from a coarser covered Levi

Let \(\widetilde G\) be the cover of \(\mathrm{GL}_{md}(F)\), \(\widetilde M_I\) the covered standard
Levi of the uniform shape with \(m\) blocks of size \(d\), and \(\widetilde M_J\supseteq\widetilde
M_I\) a coarser covered standard Levi. The module describes the normalized Jacquet module
\(r_I(i_J A)\) of an induction from \(\widetilde M_J\) by the geometric lemma of Bernstein and
Zelevinsky.

## Main results

- `kpUniformJacquet_coarseInduction_pieces`: if the normalized Jacquet modules of \(A\) along
  standard Levis of \(\widetilde M_J\) not containing \(\widetilde M_I\) vanish, then \(r_I(i_J A)\)
  has a finite filtration whose graded pieces are zero or isomorphic to the block-permutation words
  `kpUniformWord (r^J_I A) p`, for permutations \(p\) of the \(m\) blocks whose inverses preserve the
  order of the uniform blocks inside each block of \(J\) (the \(J\)-shuffles); distinct nonzero
  pieces carry distinct permutations.
- `kpUniformJacquet_coarseInduction_count_le`: if moreover \(r^J_I A\) is irreducible, the number of
  composition factors of \(r_I(i_J A)\) whose class satisfies a predicate \(Q\) is at most the number
  of \(J\)-shuffles \(p\) with \(Q\) true on the class of `kpUniformWord (r^J_I A) p`.
- `kpUniform_jacquet_vanishing_of_isSubquotient`: the vanishing hypothesis holds for subquotients of
  Jacquet modules of subquotients of an induction of a cuspidal representation of
  \(\widetilde M_I\).
- `kpUniform_coarseInduction_data_of_embedding`: if an irreducible \(A\) of \(\widetilde M_J\) embeds
  in the relative induction of an irreducible cuspidal \(A_0\) of \(\widetilde M_I\), then \(i_J A\)
  embeds in \(i_I A_0\), its uniform Jacquet module has finite length, and the vanishing hypothesis
  holds.

Auxiliary facts: `normalizes_of_conj_mem` (a lift of a permutation matrix conjugating a covered
standard Levi into itself normalizes it), `kpLeviInduction_subsingleton` and
`not_subsingleton_of_isIrreducible`.

## Proof

The geometric lemma for the cover (`kpLeviGeometricLemma`; Kaplan, Lapid and Zou, Proposition 5.7)
filters \(r_I(i_J A)\) by double cosets \(P_I w P_J\); the piece of \(w\) is an induction of a
conjugate of the Jacquet module of \(A\) along the inducing-side intersection, the standard Levi
\(\widetilde M_J\cap w^{-1}\widetilde M_I w\) of \(\widetilde M_J\). If that Jacquet module is zero,
the piece is zero. Otherwise the vanishing hypothesis says that the intersection contains the
uniform Levi \(\widetilde M_I\). Then \(w\) conjugates \(\widetilde M_I\) into itself, hence normalizes
it (`normalizes_of_conj_mem`), so the intersection equals \(\widetilde M_I\), the intersection on the
side of \(\widetilde M_I\) is \(\widetilde M_I\) as well,
\(w\) is the lift of a block permutation \(p\) with \(p^{-1}\) a \(J\)-shuffle, and the piece is the
word of \(r^J_I A\) conjugated by that lift. The identity coset is such a cell: its inducing-side
intersection is \(\widetilde M_I\), a proper Levi of \(\widetilde M_J\) when \(J\) is coarser, and it
contributes the identity word. The count then follows from `SmoothRep.ClassCount.count_of_filtration`.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, geometric lemma (Ann. Sci. ÉNS 10 (1977), §2.12), as
  extended to covers in E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §5.5, Proposition 5.7 (p. 1071).
