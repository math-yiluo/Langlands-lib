# Tempered representations of the complex classical groups: statements

This module states the description of the tempered dual of the complex classical groups $\mathrm{Sp}_{2n}(\mathbb C)$, $\mathrm{SO}_{2n+1}(\mathbb C)$ and split $\mathrm{SO}_{2m+2}(\mathbb C)$ by unitary principal series. The groups are regarded as real reductive groups (`ClassicalForm.bcComplex b n`, `ClassicalForm.specialComplex m`), as in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2–1.3 (`agikms-2410-13504-v3-pdf`). The principal series $I(\chi)$ are `bcPrincipalSeries b d` and `evenPrincipalSeries m d` of the module `ComplexClassicalPrincipalSeries`. They are attached to tuples `d` of `ComplexCharacterData`, with characters `dataCharacter d`.

Every declaration here is a definition. The statements are `Prop`-valued and are not proved in this module. They are the analytic input needed to attach Langlands parameters to irreducible tempered representations through the torus parameters of the module `ComplexClassicalParameter`.

Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`.

## Unitary equivalence

`IsUnitaryEquivalent π π'` says that some linear isometric isomorphism `π.Space ≃ₗᵢ[ℂ] π'.Space` intertwines the two actions. The two representations may live in different universes. It is the notion of equivalence in `Langlands.RealReductive.TemperedEmbeddingStatement`. The weaker `HilbertRepresentation.IsEquivalent` asks only for a continuous linear isomorphism.

## The statements for $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$

Here `b : SplitBC.Family` selects the group: `.sp` for $\mathrm{Sp}_{2n}$ and `.oddSO` for $\mathrm{SO}_{2n+1}$.

* `BCTemperedPresentationStatement b n`: consider measurable and Borel structures on `(bcComplex b n).zeroGroup`, a Haar measure $\mu_0$ on it, and a Hilbert representation $\pi$ of `SplitBC.points b n ℂ` in any universe. If $\pi$ is irreducible, unitary and tempered for $\mu_0$ (`Langlands.RealReductive.IsTempered`), then some `d` with `IsUnitary (dataCharacter d)` satisfies `IsUnitaryEquivalent π (bcPrincipalSeries b d)`.
* `BCPrincipalSeriesIrreducibleStatement b n`: for every `d` with unitary characters, `bcPrincipalSeries b d` is irreducible. There is no regularity hypothesis on the characters, so singular characters are included. For example, $\chi_i=\chi_j^{\pm1}$ for some $i\ne j$, or $\chi_i$ trivial, are allowed.
* `BCPrincipalSeriesDisjointStatement b n`: if `d` and `d'` have unitary characters and `(bcPrincipalSeries b d).IsEquivalent (bcPrincipalSeries b d')`, then `WeylRelated (dataCharacter d) (dataCharacter d')`. That is, the characters differ by a signed permutation, the action of the Weyl group of type $B_n=C_n$.
* `BCPrincipalSeriesWeylStatement b n`: if `d` has unitary characters and `WeylRelated (dataCharacter d) (dataCharacter d')`, then `bcPrincipalSeries b d` and `bcPrincipalSeries b d'` are unitarily equivalent.

## The statements for split $\mathrm{SO}_{2m+2}(\mathbb C)$

`EvenTemperedPresentationStatement m`, `EvenPrincipalSeriesIrreducibleStatement m`, `EvenPrincipalSeriesDisjointStatement m` and `EvenPrincipalSeriesWeylStatement m` are the same statements for `specialComplex m`, `ClassicalForm.evenSO m true ℂ` and `evenPrincipalSeries m d`, with $m+1$ characters. The Weyl group of type $D_{m+1}$ consists of the signed permutations with an even number of sign changes. So `WeylRelated` is replaced by `EvenWeylRelated` in the disjointness and Weyl statements. With these, the characters, and hence the parameters, are determined up to $\mathrm{SO}_{2m+2}(\mathbb C)$-conjugacy. The coarser relation `WeylRelated` corresponds to the orbit of the outer reflection, that is to $\mathrm{O}_{2m+2}(\mathbb C)$-conjugacy of parameters.

## Sources and how they give the statements

For the connected complex semisimple groups considered here, the parabolic pair `bcBorel b n` or `evenBorel m` is a minimal parabolic subgroup $MAN$. Here $M$ is the compact diagonal torus and $MA$ is the diagonal torus. The characters of $M$ are the $\prod_i t_i^{k_i}$, and $\nu_\chi$ runs over $\mathfrak a^*_{\mathbb C}$. So `bcPrincipalSeries b d` and `evenPrincipalSeries m d` run over the principal series $\pi_{\delta,\nu}$, $\delta\in\widehat M$, $\nu\in\mathfrak a^*_{\mathbb C}$. Unitary characters correspond to imaginary $\nu$, which give the full unitary principal series.

* Irreducibility: Wallach, *Cyclic vectors and irreducibility for principal series representations*, Trans. AMS 158 (1971), Theorem 4.1, printed p. 112. Every member of the unitary principal series of a connected complex semisimple Lie group is irreducible.
* Weyl invariance: Wallach (1971), Theorem 3.4, printed p. 112, a result of Bruhat. $\pi_{\delta,\nu}$ is unitarily equivalent to $\pi_{s\delta,s\nu}$ for $s\in W(A)$. For a complex group, $W(A)$ is the Weyl group of the complex group, which acts on the characters $\chi$ of the diagonal torus by the signed permutations above.
* Disjointness: Duflo, *Représentations irréductibles des groupes semi-simples complexes*, LNM 497 (1975), Proposition V.3.7, printed p. 85. If the irreducible Harish-Chandra modules attached to $(\mu,\lambda)$ and $(\mu',\lambda')$ are equivalent, then $(\mu',\lambda')=w(\mu,\lambda)$ for some $w\in W$. A continuous intertwining isomorphism of Hilbert representations restricts to an isomorphism of the Harish-Chandra modules of $K$-finite vectors. By the irreducibility statement, these modules are the irreducible ones attached to $\chi$ and $\chi'$.
* Tempered presentation: by Harish-Chandra's embedding theorem (`Langlands.RealReductive.TemperedEmbeddingStatement`), an irreducible unitary tempered representation is unitarily induced from a cuspidal parabolic pair with an imaginary exponent. In a complex group the only cuspidal parabolic subgroups are the minimal ones, because only there does ${}^0M$, a compact torus, have discrete series. All minimal parabolic subgroups are conjugate to the Borel subgroup. So $\pi$ is a unitary principal series $I(\chi)$ with $\chi$ unitary. The irreducibility statement shows that this $I(\chi)$ is irreducible. Duflo (1975), Proposition V.2.2, printed p. 81, gives the corresponding classification of all irreducible Harish-Chandra modules. Each one is the module attached to a minimal $K$-type $\delta$ and some $\lambda$.

The low ranks are included. For $n=0$ the group is trivial. For $m=0$ the group $\mathrm{SO}_2(\mathbb C)$ is the diagonal torus, which is not semisimple, so the cited theorems do not apply to it. Then $I(\chi)$ is induced from the whole group, and each statement reduces to a statement about the one-dimensional representation given by the character $\chi$.
