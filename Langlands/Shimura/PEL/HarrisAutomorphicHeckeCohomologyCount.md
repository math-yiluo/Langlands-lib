# Hecke multiplicities in the cohomology of automorphic forms as a count

Let \(\rho\) be an algebraic representation of the Harris similitude group
\(GG\) on a finite-dimensional vector space \(W\) over a number field
\(K\) equipped with an embedding \(K\to\mathbb C\) (`[NumberField K]`,
`[Algebra K ℂ]`), with
complexification \(\xi = \mathbb C\otimes_K W\), and suppose \(\xi\) has
central character \(\chi\) on the centre of \(GG(\mathbb R)\). Let
\(\chi_0 = (\chi|_{\mathbb R_{>0}})^{-1}\) on the positive real scalars. The
Hecke module studied in Matsushima's formula
(`CMHarrisAutomorphicMatsushimaHeckeStatement`) is
\[
M^i_J = \Bigl(\bigoplus_{\chi'} H^i\bigl(\mathfrak g_{\mathbb C},K_\infty;
  \mathcal A_{\chi'}\otimes\xi_{\chi'^{-1}}\bigr)\Bigr)^J ,
\]
the sum over the characters \(\chi'\) of \(\mathbb R_{>0}\), where
\(\mathcal A_{\chi'}\) are the automorphic forms on which \(\mathbb R_{>0}\)
acts by \(\chi'\) and \(\xi_{\chi'^{-1}}\) the vectors of \(\xi\) on which it
acts by \(\chi'^{-1}\) (`automorphicCharacterCohomologyAction`). Every
summand with \(\chi'\ne\chi_0\) vanishes, because then
\(\xi_{\chi'^{-1}} = 0\); the summand \(\chi' = \chi_0\) is the one possibly
nonzero summand, and its coefficient space is all of
\(\xi_{\chi_0^{-1}} = \xi\) (it may still vanish, for instance in the degrees
in which the relative cochain spaces are zero, see
`HarrisKottwitzCohomologyDegree`). Let \(J\) be a compact open
subgroup of \(GG(\mathbb A_f)\). If \(\mathcal A_{\chi_0}\) is the internal direct
sum of the images of injective maps
\(\Psi_t : (P_t)_K\otimes U_t\to\mathcal A_{\chi_0}\) intertwining the actions
of \(K_\infty\), \(\mathfrak g_{\mathbb C}\) and \(GG(\mathbb A_f)\), with
irreducible admissible \(\sigma_t\) on \(U_t\), then for an irreducible
admissible \(\pi\) with \(\pi^J\ne 0\)
\[
\dim\operatorname{Hom}_{\mathcal H(J)}(\pi^J, M^i_J)
  = \sum_{t\in F}\dim H^i(\mathfrak g_{\mathbb C},K_\infty;P_t\otimes\xi)
\]
for any finite set \(F\) of indices with \(\sigma_t\cong\pi\) containing all
such \(t\) with nonzero cohomology. This is the Hecke-module form of
Matsushima's formula (Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
VII.5; Kottwitz, *On the \(\lambda\)-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), p. 655), derived here from
an explicit decomposition.

## Statements

In the namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`:

* `scalarCharacter D χ`: the restriction \(a\mapsto\chi(a)\) of a character of
  the real centre to \(\mathbb R_{>0}\) (`scalarCharacter_apply`).
* `coefficientKRepresentation_positiveRealScalar`: \(a\in\mathbb R_{>0}\) acts
  on \(\xi\) by \(\chi(a)\).
* `coefficientCharacterVectors_eq_top`, `coefficientCharacterVectors_eq_bot`:
  the \(\chi'\)-eigenvectors of \(\mathbb R_{>0}\) in \(\xi\) are all of
  \(\xi\) for \(\chi' = \chi|_{\mathbb R_{>0}}\) and zero otherwise.
* `coefficientCharacterCohomologyEquiv`, `finrank_coefficientCharacterCohomology`,
  `finiteDimensional_coefficientCharacterCohomology`: for
  \(\chi' = \chi|_{\mathbb R_{>0}}\), the cohomology of \(P_K\otimes\xi_{\chi'}\)
  is linearly equivalent to `relativeCohomology D C ρ P i`, hence of the same
  dimension; that dimension is finite when \(W\) is finite-dimensional over
  \(K\) (`finiteDimensional_coefficientCharacterCohomology`, which assumes
  `Module.Finite K W`).
* `automorphicCharacterCohomology_subsingleton`: for \(\chi'\ne\chi_0\), the
  summand \(H^i(\mathfrak g_{\mathbb C},K_\infty;\mathcal A_{\chi'}\otimes\xi_{\chi'^{-1}})\)
  is zero.
* `finrank_heckeHom_automorphicCohomology_eq_sum hχ P σU Ψ hinj hint hK hL hG hσa hσi π hπa hπi J hJ i F hF hF'`:
  the formula above, for \(W\) finite-dimensional over \(K\)
  (`Module.Finite K W`) and \(J\) a compact open subgroup
  (`CompactOpenLevel`).

Two generic lemmas, in the namespaces of the objects they concern:

* `Langlands.Archimedean.HarishChandraPair.tensorCohomology_subsingleton_of_subsingleton_right`:
  relative cohomology of \(V\otimes W\) vanishes when \(W = 0\).
* `Langlands.Shimura.LevelHecke.finrank_heckeHom_quotientDirectSumFixedVectors_eq_card`
  and `..._eq_sum`: let \(J\) be a compact open subgroup of a topological group,
  \(\pi\) an irreducible admissible representation with \(\pi^J\ne 0\), and
  \(\bigoplus_i M_i/p_i\) a direct sum of representations in which all summands
  but \(i_0\) vanish. For a locally finite decomposition of the summand
  \(i_0\) into irreducible admissible representations \(N_t\), by inclusions
  intertwining the group actions, such that the set \(S\) of indices \(t\)
  with \(N_t\cong\pi\) is finite, the dimension of
  \(\operatorname{Hom}_{\mathcal H(J)}(\pi^J,(\bigoplus_i M_i/p_i)^J)\) is
  \(|S|\). For a decomposition into \(n_t\) copies of \(N_t\) for each \(t\),
  and a finite set \(F\) of indices \(t\) with \(N_t\cong\pi\) containing every
  such \(t\) with \(n_t\ne 0\), that dimension is \(\sum_{t\in F} n_t\).

## Proofs

*Coefficients.* The element \(a\in\mathbb R_{>0}\) is central, so it acts on
\(\xi\) by \(\chi(a)\); hence the \(\chi'\)-eigenspace is everything when
\(\chi' = \chi|_{\mathbb R_{>0}}\), and is zero otherwise (a vector \(v\) in it
satisfies \((\chi'(a)-\chi(a))v = 0\) for an \(a\) with
\(\chi'(a)\ne\chi(a)\)). For \(\chi' = \chi|_{\mathbb R_{>0}}\), the inclusion
\(\xi_{\chi'}\to\xi\) is a bijective intertwiner, which induces a linear
equivalence on cohomology (`cohomologyEquivOfBijective`); for
finite-dimensional \(W\), finiteness of the dimension is
`finiteDimensional_relativeCohomology`. For \(\chi'\ne\chi_0\),
\(\chi'^{-1}\ne\chi|_{\mathbb R_{>0}}\), so the coefficient module is zero and
the summand vanishes by `tensorCohomology_subsingleton_of_subsingleton_right`.

*Generic count.* By `directSumSingleEquiv`, the direct sum is identified with
its summand \(i_0\), and the decomposition is transported along this
equivalence (`LocallyFiniteDecomposition.congr`); the count is then
`finrank_heckeHom_fixedVectors_eq_card` from
`Langlands.Shimura.LevelHeckeHomLocallyFinite`. For the sum version, the
indices are the pairs \((t,c)\) with \(c < n_t\); those equivalent to \(\pi\)
are the pairs over \(t\in F\) (by the hypotheses on \(F\)), and there are
\(\sum_{t\in F} n_t\) of them.

*Main formula.* `HarishChandraPair.tensorCohomologyHeckeDecomposition` (from
`Langlands.Shimura.RelativeCohomologyHeckeDecomposition`) decomposes
\(H^i(\mathfrak g_{\mathbb C},K_\infty;\mathcal A_{\chi_0}\otimes\xi_{\chi_0^{-1}})\)
into copies of the \(U_t\), with
\(\dim H^i(\mathfrak g_{\mathbb C},K_\infty;(P_t)_K\otimes\xi_{\chi_0^{-1}})\)
copies for each \(t\), compatibly with the action of \(GG(\mathbb A_f)\)
(`tensorCohomologyHeckeDecomposition_intertwining`). All other summands of
\(M^i\) vanish, so the generic sum version applies with
\(n_t = \dim H^i(\mathfrak g_{\mathbb C},K_\infty;P_t\otimes\xi)\) after
`finrank_coefficientCharacterCohomology`.
