# Principal series of the complex classical groups

This module defines the normalized principal series $I(\chi)$ of the complex classical groups $\mathrm{Sp}_{2n}(\mathbb C)$, $\mathrm{SO}_{2n+1}(\mathbb C)$ and split $\mathrm{SO}_{2m+2}(\mathbb C)$. The groups are regarded as real reductive groups, as in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2–1.3 (`agikms-2410-13504-v3-pdf`). In the Library they are `ClassicalForm.bcComplex b n` and `ClassicalForm.specialComplex m`. The representation $I(\chi)$ is induced from the upper triangular Borel subgroup. It is attached to an $n$-tuple of characters
$$\chi_i(z)=\Bigl(\frac{z}{|z|}\Bigr)^{k_i}|z|^{2s_i},\qquad k_i\in\mathbb Z,\ s_i\in\mathbb C,$$
of $\mathbb C^\times$. The construction is the one of Knapp, *Local Langlands correspondence: the archimedean case*, PSPM 55 Part 2 (1994), (4.1)–(4.2), p. 405 (`knapp-1994-archimedean-llc`). There it is made for $\mathrm{GL}_n(\mathbb C)$ with unitary, that is normalized, induction. Here the same construction is carried out for the three classical families.

The module contains definitions and the facts needed to state them. It proves nothing about the representations $I(\chi)$, such as irreducibility or equivalences. Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`, and every declaration is proved. The torus characters `TorusCharacter n` are those of the module `ComplexClassicalParameter`.

## The Borel pairs

The parabolic pairs of `bcComplex b n` and `specialComplex m` attached to flags are `ClassicalForm.bcFlag` and `ClassicalForm.specialFlag`. They take a self-dual labelling of the coordinates by integers. Their Levi subgroup consists of the matrices that are block diagonal for the labels.

* `borelLabel N x` is $2x-(N-1)$ for a coordinate $x\in\{0,\dots,N-1\}$. These labels are strictly increasing, so pairwise distinct (`borelLabel_injective`). The reversed coordinate $N-1-x$ gets the negative label (`borelLabel_rev`), so the labelling is self-dual (`borelLabel_isSelfDual`).
* `bcBorel b n` is the flag pair of `bcComplex b n` with the labels `borelLabel (SplitBC.size b n)`. Its parabolic subgroup is the Borel subgroup of upper triangular matrices.
* `evenBorel m` is the flag pair of `specialComplex m` with the labels `borelLabel (2m+2)`. Distinct labels never form a residual plane (`not_isResidualPlane_borelLabel`), which is the hypothesis of the scalar splitting for the even orthogonal group.
* `bcBorel_scalar` and `evenBorel_scalar` give the scalar splitting `FlagPair.HasScalarSplit`. Through `FlagPair.mem_levi_iff_of_scalar`, `bcBorel_levi_offDiag` and `evenBorel_levi_offDiag` show that every element of the Levi subgroup is a diagonal matrix, because the labels are distinct.
* By `Langlands.RealReductive.ParabolicPair.zeroLeviSubgroup_le_leviSubgroup`, the subgroup ${}^0M$ of a parabolic pair lies in its Levi subgroup $MA$.

For these pairs the Levi subgroup $MA$ is the diagonal torus $(\mathbb C^\times)^n$. Its subgroup ${}^0M$, on which every continuous real character has square one, is the compact torus $\{|t_i|=1\}$. The split part $\mathfrak a$ consists of the real diagonal matrices in the Lie algebra. The module does not prove these descriptions. It uses only that the elements of ${}^0M$ are diagonal.

## Diagonal entries

The section `DiagonalUnits` works with a subgroup $H$ of $\mathrm{GL}_N(\mathbb C)$ and a subgroup $L$ of $H$ consisting of diagonal matrices.

* `diag_mul_apply`: if $A$ is diagonal, the diagonal entries of $AB$ are $A_{xx}B_{xx}$.
* `diag_entry_mul_inv` and `diag_entry_inv_mul`: for $g\in L$ the diagonal entries of $g$ and $g^{-1}$ are inverse to each other.
* `diagonalUnits L hL : L →* (Fin N → ℂˣ)` sends $g$ to its diagonal entries, as units. `diagonalUnits_apply` gives its values.
* `continuous_diagonalUnits`: this homomorphism is continuous for the subspace topologies. The entries of $g$ and of $g^{-1}$ depend continuously on $g$ in the units of the matrix algebra.

## The inducing data

* `torusProduct χ r : (Fin N → ℂˣ) →* ℂˣ`, for $r:\{0,\dots,n-1\}\to\{0,\dots,N-1\}$, is $t\mapsto\prod_i\chi_i(t_{r(i)})$. It is continuous (`continuous_torusProduct`).
* `exponentDual P r c`, for a parabolic pair `P` of a real reductive group with matrix algebra $M_N(\mathbb C)$ and $c\in\mathbb C^n$, is the real linear form $H\mapsto\sum_i c_i\,H_{r(i),r(i)}$ on the split part. It is an element of `P.ComplexDual`, that is $\mathfrak a^*_{\mathbb C}$. `exponentDual_apply` gives its values.
* `dataCharacter d : TorusCharacter n` takes the characters of a tuple `d` of `Langlands.LocalFactor.Archimedean.ComplexCharacterData`. Such a datum is a continuous character of `ComplexWeil` $=\mathbb C^\times$ with a weight $k\in\mathbb Z$ and an exponent $s\in\mathbb C$, and the character is $z\mapsto(z/|z|)^{k}|z|^{2s}$.

## The principal series

For $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$, the torus coordinates are the first $n$ coordinates `SplitBC.row b i` of the model.

* `bcInducing b χ` is the character $g\mapsto\prod_i\chi_i(g_{ii})$ of ${}^0M$ of `bcBorel b n`. `bcInducing_apply` gives its values, and `continuous_bcInducing` shows that it is continuous.
* `bcExponent b d` is `exponentDual` with the coordinates `row b` and the coefficients $2s_i$. Thus $\nu_\chi(H)=\sum_i 2s_i H_{ii}$.
* `bcPrincipalSeries b d : HilbertRepresentation (SplitBC.points b n ℂ)` is
$$I(\chi)=\mathrm{Ind}_{MAN}^{G}\bigl(\delta_\chi\otimes e^{\nu_\chi}\otimes 1\bigr),$$
that is `(bcBorel b n).pair.normalizedInduction` of the one-dimensional representation `HilbertRepresentation.ofCharacter` of `bcInducing b (dataCharacter d)`, with the exponent `bcExponent b d`. The normalized induction is the one of `Langlands.RealReductive.ParabolicPair.normalizedInduction` (Knapp 1986, Ch. VII, §1, (7.2)).

For split $\mathrm{SO}_{2m+2}(\mathbb C)$, `evenInducing m χ`, `evenExponent m d` and `evenPrincipalSeries m d : HilbertRepresentation (ClassicalForm.evenSO m true ℂ)` are the same constructions for `evenBorel m`, with $m+1$ characters and the coordinates `row .sp`.

### Why these are the data of $\chi$

On the diagonal torus, the character $\prod_i\chi_i(t_i)$ of $(\mathbb C^\times)^n$ factors as a character of ${}^0M\cdot A$. On the compact torus ${}^0M$, where $|t_i|=1$, it is $\prod_i t_i^{k_i}$, which is `bcInducing`. An element $H$ of $\mathfrak a$ is a real diagonal matrix, and $\exp H$ has diagonal entries $e^{H_{ii}}$. For real $h$ one has $\chi_i(e^{h})=e^{2s_ih}$, so the character takes the value $e^{\sum_i 2s_iH_{ii}}=e^{\nu_\chi(H)}$ on $\exp H$. This is why the coefficients of `bcExponent` are $2s_i$: the absolute value of $\mathbb C$ is $|z|_{\mathbb C}=|z|^2$, as in Knapp (4.1). These identifications are the motivation for the definitions. The module does not state them as theorems.

The low ranks need no separate treatment. For $n=0$ the torus is trivial and $I(\chi)$ is induced from the trivial character. For $m=0$ the group $\mathrm{SO}_2(\mathbb C)$ is its own diagonal torus.
