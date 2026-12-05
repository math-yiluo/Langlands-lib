# Conjugation of covered Levi induction by a minimal permutation

Let \(F\) be a nonarchimedean local field, \(n\) an integer that is nonzero in \(F\), and
\(\widetilde{\mathrm{GL}}_r(F)\) the central extension of \(\mathrm{GL}_r(F)\) by the \(n\)-th
roots of unity given by a central two-cocycle `σ`, with local split data `D`. For a set \(J\) of
simple roots, \(\widetilde M_J\) = `kpStandardLevi σ J` is the preimage of the standard Levi
subgroup with root set \(J\).

Let \(J \subseteq A\) and let \(w\) be a permutation of the coordinates that is the minimal
representative of its double coset with respect to the root shapes of \(J\) and \(A'\)
(`Geometric.IsMinimalRepresentative`), and that carries every block of \(J\) into a block of
\(A'\) (`BlocksInto J A' w`). Write \(wJ\) = `conjugateRoots J w` for the root set whose blocks are
the images of the blocks of \(J\). Let \(g\) be an element of the cover lying over the permutation
matrix \(P_w\), and suppose \(x \in \widetilde M_{A'} \iff g^{-1} x g \in \widetilde M_A\) for
every \(x\) in the cover (hypothesis `hgA`). Equivalently,
\[
  g\,\widetilde M_A\,g^{-1} = \widetilde M_{A'},
\]
so the inner automorphism \(y \mapsto g y g^{-1}\) carries \(\widetilde M_A\) onto
\(\widetilde M_{A'}\), and its inverse \(x \mapsto g^{-1} x g\) carries \(\widetilde M_{A'}\) onto
\(\widetilde M_A\).
The module proves that the conjugate by \(g\) of the normalized parabolic induction
\(i^{A}_{J} \rho\) from \(\widetilde M_J\) to \(\widetilde M_A\) is isomorphic to the normalized
induction \(i^{A'}_{wJ}({}^g\rho)\) of the conjugate representation. This is a transport of
structure of the kind used for the Weyl group terms of the geometric lemma (Bernstein and
Zelevinsky, *Induced representations of reductive p-adic groups. I*, Ann. Sci. École Norm. Sup.
10 (1977), §2), here for the covering group and for an element that conjugates one standard Levi
onto another.

## Results

- `blocksInto_inv_conjugateRoots`: under the hypotheses on \(w\), the inverse \(w^{-1}\) carries
  every block of \(wJ\) into a block of \(J\).
- `mem_unipotent_conjugateRoots_of_conj`: for \(g \in M_A\) (in \(\mathrm{GL}_r\) over any
  commutative ring) with \(P_w^{-1} g P_w \in U_J\), the element \(g\) lies in the unipotent
  radical \(U_{wJ}\). The proof first places \(g\) in the parabolic \(P_{wJ}\) (the conjugate of
  the parabolic \(P_J\) inside the Levi, `conj_mem_parabolic_iff_of_levi`), and then applies the
  unipotent conjugation lemma `conj_mem_unipotent_of_unipotent` to \(w^{-1}\), which carries the
  blocks of \(wJ\) into the blocks of \(J\).
- `mem_kpStandardLevi_conjugateRoots_iff`: if \(g\) lies over \(P_w\), then
  \(x \in \widetilde M_{wJ} \iff g^{-1} x g \in \widetilde M_J\) (from the linear statement
  `mem_conjugateRoots_levi_iff`). This supplies the hypothesis `hgJ` of the main construction.
- `kpLeviInductionConjugationIso σ D hn hJA hw hs g hg hgA hgJ ρ`: the isomorphism
  \[
    {}^g\bigl(i^{A}_{J}\rho\bigr) \;\cong\; i^{A'}_{wJ}\bigl({}^g\rho\bigr),
  \]
  where conjugation of a smooth representation by \(g\) is the functor
  `Aubert.General.conjugationFunctor`, and \(i^{A}_{J}\) is `kpLeviInduction σ D hn hJA`.

## Proof

Since \(g\,\widetilde M_A\,g^{-1} = \widetilde M_{A'}\), the map \(x \mapsto g^{-1} x g\) from
the target Levi \(\widetilde M_{A'}\) to the source Levi \(\widetilde M_A\) is a topological
isomorphism \(e : \widetilde M_{A'} \to \widetilde M_A\) (`Aubert.General.conjugationEquiv`).
The conjugate \({}^g\pi\) of a representation \(\pi\) of \(\widetilde M_A\) is its pullback along
\(e\), that is, \({}^g\pi(x) = \pi(g^{-1} x g)\) for \(x \in \widetilde M_{A'}\). The general
transport lemma `Aubert.General.GroupTransport.inductionIsoApp` identifies the pullback along
\(e\) of a normalized induction from a semidirect decomposition \(P = M \ltimes U\) of
\(\widetilde M_A\) with the normalized induction from the pulled-back decomposition of
\(\widetilde M_{A'}\), provided \(e\) matches the parabolic subgroups, the Levi subgroups and the
unipotent radicals. The proof checks the three matchings for the standard decompositions
\(\widetilde P_J \cap \widetilde M_A = \widetilde M_J \ltimes \widetilde U_J\) and
\(\widetilde P_{wJ} \cap \widetilde M_{A'} = \widetilde M_{wJ} \ltimes \widetilde U_{wJ}\):

- parabolics: by `conj_mem_parabolic_iff_of_levi` after projecting to \(\mathrm{GL}_r(F)\);
- Levi subgroups: by the hypothesis `hgJ`;
- unipotent radicals: membership in the covered unipotent radical is tested on the projection
  together with the canonical splitting over unipotent elements
  (`conj_mem_kpStandardUnipotent`); in one direction the projection condition is
  `conj_mem_unipotent_of_conjugateRoots`, in the other it is
  `mem_unipotent_conjugateRoots_of_conj`.

Both unipotent radicals are closed (`kpStandardUnipotent_isClosed`). The representation of
\(\widetilde M_{wJ}\) produced by the transport lemma is \(\rho\) read through the restriction of
\(e\), which agrees with `conjugationFunctor g hgJ` applied to \(\rho\) by definition; the
identity linear map is therefore an isomorphism of smooth representations between them, and
applying the induction functor to it completes the isomorphism.
