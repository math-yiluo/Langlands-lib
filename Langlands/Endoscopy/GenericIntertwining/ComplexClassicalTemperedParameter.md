# The bounded Langlands parameter of a tempered representation of a complex classical group

This module attaches bounded Langlands parameters $\varphi:\mathbb C^\times\to\widehat G$ to the irreducible unitary tempered representations of $\mathrm{Sp}_{2n}(\mathbb C)$, $\mathrm{SO}_{2n+1}(\mathbb C)$ and split $\mathrm{SO}_{2m+2}(\mathbb C)$. These groups are regarded as real reductive groups, as in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2–1.3 (`agikms-2410-13504-v3-pdf`). The construction follows the complex local Langlands correspondence, which Knapp describes for $\mathrm{GL}_n(\mathbb C)$ by principal series induced from characters of the diagonal torus (Knapp, *Local Langlands correspondence: the archimedean case*, Proc. Sympos. Pure Math. 55 (1994), Part 2, §4, (4.1)–(4.5) and Theorem 5, printed pp. 405–406, `knapp-1994-archimedean-llc`). Write $\pi$ as a unitary principal series $I(\chi)$ and send $z$ to the diagonal element $\operatorname{diag}(\chi_1(z),\dots,\chi_n(z),[1],\chi_n(z)^{-1},\dots,\chi_1(z)^{-1})$ of the dual group.

It uses the following:

* the torus parameters `bcParameter`, `dualParameter`, `evenParameter`, the conjugacy relation `ConjugateIn` and `IsBoundedParameter` of the module `ComplexClassicalParameter`;
* the principal series `bcPrincipalSeries b d` and `evenPrincipalSeries m d` of `ComplexClassicalPrincipalSeries`;
* the statements of `ComplexClassicalTemperedStatements`, namely the tempered presentation and disjointness. These enter only as hypotheses of the theorems that need them.

All results here are proved. Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`. Here `b : SplitBC.Family` is `.sp` for $\mathrm{Sp}_{2n}$, with dual group $\mathrm{SO}_{2n+1}(\mathbb C)$, and `.oddSO` for $\mathrm{SO}_{2n+1}$, with dual group $\mathrm{Sp}_{2n}(\mathbb C)$ (`dualFamily b`). The dual group of split $\mathrm{SO}_{2m+2}$ is $\mathrm{SO}_{2m+2}(\mathbb C)$ (`ClassicalForm.evenSO m true ℂ`).

## Unitary equivalence and conjugacy

`IsUnitaryEquivalent.refl`, `.symm` and `.trans` show that unitary equivalence is an equivalence relation. The representations may live in different universes. `IsUnitaryEquivalent.isEquivalent` shows that it implies `HilbertRepresentation.IsEquivalent`: the linear isometric isomorphism is a continuous linear isomorphism.

`ConjugateIn.refl`, `.symm` and `.trans` show that `ConjugateIn K` is an equivalence relation on homomorphisms $\mathbb C^\times\to H$. `ConjugateIn.mono` enlarges `K`. `ConjugateIn.continuous` and `ConjugateIn.isBoundedParameter` show that conjugation by a fixed $g$ preserves continuity and bounded matrix entries. For the bound, `norm_mul_mul_apply_le` estimates the entry $(BAB')_{ij}$ by $\sum_{l,k}\lVert B_{ik}\rVert\,C\,\lVert B'_{lj}\rVert$ when all entries of $A$ are bounded by $C$.

## The normalization over $\mathbb C$

The normalized absolute value of $\mathbb C$ is $|z|_{\mathbb C}=z\bar z=\lVert z\rVert^2$. This is `Langlands.Weil.Archimedean.complexNorm`. Knapp writes the characters of $\mathbb C^\times$ as $z\mapsto[z]^l|z|_{\mathbb C}^{\,t}$ with $[z]=z/\lVert z\rVert$ (Knapp (1994), (4.1), printed p. 405). `ComplexCharacterData` writes a character as $z\mapsto (z/\lVert z\rVert)^k\lVert z\rVert^{2s}$. `character_eq_complexNorm` rewrites this as $(z/\lVert z\rVert)^k\,|z|_{\mathbb C}^{\,s}$. So $(k,s)$ is the pair $(l,t)$ of Knapp's normalization. The proof uses $|z|_{\mathbb C}=\lVert z\rVert\cdot\lVert z\rVert$ and $(ab)^s=a^sb^s$ for $a,b\ge 0$.

`exponent_re_eq_zero`: if the character is unitary, then $\operatorname{Re}s=0$. Evaluate at $z=2$: $1=\lVert 2^{2s}\rVert=2^{2\operatorname{Re}s}$, and taking logarithms gives $\operatorname{Re}s=0$.

## Unitarity of the unitary principal series

`isUnitary_bcPrincipalSeries` and `isUnitary_evenPrincipalSeries`: if `dataCharacter d` is unitary, then $I(\chi)$ is a unitary representation. Both apply `Langlands.RealReductive.ParabolicPair.isUnitary_normalizedInduction_of_cartan`, which needs two hypotheses:

* The inducing character line is unitary. `norm_torusProduct` shows that the inducing character $\prod_i\chi_i(t_i)$ has absolute value $1$. `isUnitary_ofCharacter_of_norm_eq_one` turns this into unitarity of `HilbertRepresentation.ofCharacter`.
* The exponent is imaginary. `bcExponent_re` and `evenExponent_re` show $\operatorname{Re}\nu_\chi(X)=0$ for $X$ in the split part. Here $\nu_\chi(X)=\sum_i 2s_iX_{ii}$, and $\operatorname{Re}s_i=0$. The split part is fixed by the Cartan involution, the conjugate transpose, so its diagonal entries are real (`bcBorel_splitPart_im`, `evenBorel_splitPart_im`).

## The parameter for $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$

`IsBCParameter b π φ` is a definition. It says that, for some `d` with `IsUnitary (dataCharacter d)`, we have `IsUnitaryEquivalent π (bcPrincipalSeries b d)` and `φ` is conjugate in `points (dualFamily b) n ℂ` to `dualParameter b (dataCharacter d)`. So $\varphi$ is determined by an actual identification of $\pi$ with a principal series. The definition places no regularity condition on $\chi$, so singular characters are included.

* `isBCParameter_bcPrincipalSeries`: the diagonal parameter of a unitary $\chi$ is a parameter of $I(\chi)$.
* `IsBCParameter.conjugate`: a conjugate of a parameter is a parameter. `IsBCParameter.of_isUnitaryEquivalent`: unitarily equivalent representations have the same parameters.
* `IsBCParameter.continuous` and `IsBCParameter.isBoundedParameter`: every parameter is a continuous homomorphism $\mathbb C^\times\to\widehat G$ with bounded image. The diagonal parameter of a unitary character has both properties (`continuous_bcParameter`, `isBoundedParameter_bcParameter_iff`), and conjugation preserves them.
* `IsBCParameter.isUnitary`: a representation with a parameter is unitary, by the unitarity of $I(\chi)$.
* `exists_isBCParameter`: assume `BCTemperedPresentationStatement b n`. Then every irreducible unitary tempered $\pi$ has a parameter, and the parameter is continuous and bounded.
* `IsBCParameter.conjugateIn`: assume `BCPrincipalSeriesDisjointStatement b n`. Then two parameters of the same $\pi$ are conjugate in the dual group. If $\pi\cong I(\chi)$ and $\pi\cong I(\chi')$, then $I(\chi)$ and $I(\chi')$ are equivalent. Disjointness then gives `WeylRelated χ χ'`, and `bcParameter_conjugate` turns the signed permutation into conjugacy of the diagonal parameters.

`bcTemperedData b hT μ₀ π hi hu ht` is the character data that the tempered presentation `hT` chooses for $\pi$. `bcTemperedParameter b hT μ₀ π hi hu ht` is the bounded Langlands parameter: the diagonal homomorphism $\mathbb C^\times\to\widehat G$ of these characters. `isBCParameter_bcTemperedParameter`, `continuous_bcTemperedParameter` and `isBoundedParameter_bcTemperedParameter` show that it is a continuous, bounded parameter of $\pi$. Under disjointness, `IsBCParameter.conjugateIn` shows that it does not depend on the choice, up to conjugacy in the dual group.

## The parameter for split $\mathrm{SO}_{2m+2}(\mathbb C)$

`IsEvenParameter m π φ` is the same definition for `evenPrincipalSeries m d`, with $m+1$ characters. Here $\varphi$ takes values in $\mathrm{SO}_{2m+2}(\mathbb C)$, and conjugacy is in $\mathrm{SO}_{2m+2}(\mathbb C)$. The results `isEvenParameter_evenPrincipalSeries`, `IsEvenParameter.conjugate`, `.of_isUnitaryEquivalent`, `.continuous`, `.isBoundedParameter`, `.isUnitary` and `exists_isEvenParameter` are as above. The chosen parameter is `evenTemperedParameter`, with `evenTemperedData`, `isEvenParameter_evenTemperedParameter`, `continuous_evenTemperedParameter` and `isBoundedParameter_evenTemperedParameter`.

The even orthogonal convention appears in uniqueness. `IsEvenParameter.conjugateIn`: assume `EvenPrincipalSeriesDisjointStatement m`. Then two parameters of the same $\pi$ are conjugate in $\mathrm{SO}_{2m+2}(\mathbb C)$. Disjointness gives `EvenWeylRelated`, a signed permutation with an even number of sign changes, and `evenParameter_conjugate` realizes it in $\mathrm{SO}_{2m+2}(\mathbb C)$. `IsEvenParameter.conjugateIn_orthogonal` deduces conjugacy under $\mathrm{O}_{2m+2}(\mathbb C)$. That is the coarser equivalence of parameters up to the outer reflection.

## Low ranks

All results hold for every $n$ and $m$, with the same proofs. For $n=0$ the group and the dual group are trivial. For $m=0$ the group $\mathrm{SO}_2(\mathbb C)$ is a torus with dual group $\mathrm{SO}_2(\mathbb C)$. Then `evenParameter 0 χ` is $z\mapsto\operatorname{diag}(\chi_1(z),\chi_1(z)^{-1})$.
