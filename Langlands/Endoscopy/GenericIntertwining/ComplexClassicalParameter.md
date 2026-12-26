# Torus parameters of the complex classical groups

This module builds the Langlands parameters of the diagonal tori of the complex classical groups $\mathrm{Sp}_{2n}(\mathbb C)$, $\mathrm{SO}_{2n+1}(\mathbb C)$ and split $\mathrm{SO}_{2m+2}(\mathbb C)$, regarded as real reductive groups as in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.3 (`agikms-2410-13504-v3-pdf`). The Weil group of $\mathbb C$ is `Langlands.Weil.Archimedean.ComplexWeil`, that is $\mathbb C^\times$. A tuple of continuous characters of $\mathbb C^\times$ gives a homomorphism into the diagonal torus of the dual group. Signed permutations of the tuple give conjugate homomorphisms. A homomorphism is bounded exactly when every character is unitary.

This is the standard torus part of the Langlands classification for complex groups. Up to conjugacy, a parameter of $W_{\mathbb C}=\mathbb C^\times$ lands in a maximal torus of the dual group. It is determined by a character of the diagonal torus of the group, up to the action of the Weyl group. The module proves the algebraic and topological facts about these homomorphisms. It contains no statement about representations.

Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`. Every declaration is proved.

## Dual groups and coordinates

The matrix models are those of `ArchimedeanClassicalGroups` and `SplitBC`:

* The dual group of $\mathrm{Sp}_{2n}$ (`bcComplex .sp n`) is $\mathrm{SO}_{2n+1}(\mathbb C)$, realized as `SplitBC.points .oddSO n ℂ`.
* The dual group of $\mathrm{SO}_{2n+1}$ (`bcComplex .oddSO n`) is $\mathrm{Sp}_{2n}(\mathbb C)$, realized as `SplitBC.points .sp n ℂ`. `dualFamily` swaps the two families.
* The dual group of split $\mathrm{SO}_{2m+2}$ (`specialComplex m`) is $\mathrm{SO}_{2m+2}(\mathbb C)$, realized as `ClassicalForm.evenSO m true ℂ`. `evenGram_eq` shows that its Gram matrix is the antidiagonal matrix of ones `evenForm m`. The full orthogonal group `ClassicalForm.evenO m true ℂ` is used for the outer orbit.

In each model, coordinate $i<n$ (`SplitBC.row b i`, counting from zero) and its reverse form a pair. The reverse is $2n-1-i$ in the symplectic model and $2n-i$ in the odd orthogonal model, whose middle coordinate $n$ is fixed by reversal. `SplitBC.diagonal b t` is the matrix
$$\operatorname{diag}(t_1,\dots,t_n,[1],t_n^{-1},\dots,t_1^{-1}),$$
where the middle entry $1$ occurs only in the odd orthogonal model. `weight_row_eq`, `weight_rev_row` and `weight_middle` give its entries, and `coord_cases` splits a coordinate into these three kinds. For $\mathrm{SO}_{2m+2}$ the symplectic-size coordinates are used with rank $m+1$. `diagonal_mem_evenSO` shows that the diagonal matrices of size $2m+2$ lie in $\mathrm{SO}_{2m+2}(\mathbb C)$.

## Torus characters and the Weyl relation

* `TorusCharacter n` is `Fin n → (ComplexWeil →ₜ* ℂˣ)`. Its elements are $n$-tuples of continuous characters of $\mathbb C^\times$, that is, characters of the diagonal torus $(\mathbb C^\times)^n$.
* `IsUnitary χ`: every $\chi_i(z)$ has absolute value one.
* `WeylRelated χ χ'`: there are a permutation $\sigma$ of `Fin n` and signs $\varepsilon$ with $\chi'_i=\chi_{\sigma(i)}^{\pm1}$, inverted exactly when $\varepsilon_i$ holds. This is the action of the hyperoctahedral group, the Weyl group of $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$. For $\mathrm{SO}_{2n}$ it is the Weyl group extended by the outer reflection.
* `EvenWeylRelated χ χ'`: the same with an even number of inversions, which is the Weyl group of $\mathrm{SO}_{2n}$.
* `torusValue χ : ComplexWeil →* (Fin n → ℂˣ)` evaluates all coordinates at once. `torusValue_signed` rewrites a signed permutation of the characters as `signedTorus σ ε` applied to the torus values.

## The parameters

* `bcParameter b χ : ComplexWeil →* SplitBC.points b n ℂ` is $z\mapsto\operatorname{diag}(\chi_1(z),\dots,\chi_n(z),[1],\chi_n(z)^{-1},\dots,\chi_1(z)^{-1})$. It lands in the model because of `SplitBC.torusStatement`. `bcParameter_apply` gives its entries.
* `dualParameter b χ` is `bcParameter (dualFamily b) χ`. It is the parameter, with values in the dual group, of the character `χ` of the diagonal torus of `bcComplex b n`.
* `evenParameter m χ : ComplexWeil →* ClassicalForm.evenSO m true ℂ`, for `χ : TorusCharacter (m + 1)`, is the same diagonal homomorphism into $\mathrm{SO}_{2m+2}(\mathbb C)$.

The low ranks need no separate treatment. For $n=0$ the parameter is the trivial homomorphism into $\mathrm{SO}_1(\mathbb C)$ or $\mathrm{Sp}_0(\mathbb C)$. For $m=0$ the group $\mathrm{SO}_2(\mathbb C)$ is its own diagonal torus, and `evenParameter 0 χ` is $z\mapsto\operatorname{diag}(\chi_1(z),\chi_1(z)^{-1})$.

## Continuity and boundedness

* `ConjugateIn K φ φ'`, for subgroups `K` and `H` of $\mathrm{GL}_N(\mathbb C)$ and homomorphisms `φ φ' : ComplexWeil →* H`: some $g\in K$ satisfies $\varphi'(z)=g\,\varphi(z)\,g^{-1}$ for all $z$. With `K` the dual group this is dual conjugacy. With `K = evenO m true ℂ` and `H = evenSO m true ℂ` it is conjugacy under the full orthogonal group, the outer orbit for $\mathrm{SO}_{2m+2}$.
* `IsBoundedParameter φ`: the matrix entries of $\varphi(z)$ are bounded uniformly in $z$. The image is a group, so the inverses are bounded too. Hence this is the same as relative compactness of the image in $\mathrm{GL}_N(\mathbb C)$.
* `continuous_bcParameter` and `continuous_evenParameter`: the parameters are continuous for the subgroup topology inherited from the units of the matrix algebra.
* `isBoundedParameter_bcParameter_iff` and `isBoundedParameter_evenParameter_iff`: a parameter is bounded if and only if `IsUnitary χ`. The proof is `bounded_diagonal_torusValue_iff`. The diagonal entry in place $(i,i)$ is $\chi_i(z)$, so a bound $C$ on the entries bounds $|\chi_i(w)|$ for all $w$. If $|\chi_i(z)|>1$, then $|\chi_i(z^k)|=|\chi_i(z)|^k$ exceeds $C$ for large $k$. If $|\chi_i(z)|<1$, the same holds for $z^{-k}$. Conversely, for unitary characters every entry has absolute value at most $1$.

## Conjugacy

* `bcParameter_conjugate`: if `WeylRelated χ χ'` then `ConjugateIn (SplitBC.points b n ℂ) (bcParameter b χ) (bcParameter b χ')`. In particular `dualParameter b χ` and `dualParameter b χ'` are conjugate in the dual group.
* `evenParameter_conjugate`: if `EvenWeylRelated χ χ'` then the parameters are conjugate in $\mathrm{SO}_{2m+2}(\mathbb C)$.
* `evenParameter_conjugate_orthogonal`: if `WeylRelated χ χ'` then the parameters are conjugate in $\mathrm{O}_{2m+2}(\mathbb C)$.

The module proves these implications only. It does not prove the converses, that conjugate parameters come from Weyl-related characters.

### Proof

A signed permutation $(\sigma,\varepsilon)$ acts on the coordinates of a model by `signedPerm b σ ε`. It sends coordinate $i$ to coordinate $\sigma(i)$ or to its reverse, according to $\varepsilon_i$. It is extended to the reversed coordinates by `revExtend` and fixes the middle coordinate. `signedPerm_rev` shows that it commutes with reversal. For a monomial matrix, `monomial_mul_diagonal` is the identity
$$\mathrm{monomial}(Q,c)\cdot\operatorname{diag}(d)=\operatorname{diag}(d\circ Q^{-1})\cdot\mathrm{monomial}(Q,c).$$
Take $Q$ = `signedPerm b σ ε`. By `weight_signedTorus`, the diagonal entries of `diagonal b (signedTorus σ ε t)` are those of `diagonal b t` composed with $Q$. So conjugation by the monomial matrix carries the diagonal matrix of `signedTorus σ ε t` to that of `t`.

* For the split $\mathrm{Sp}$ and odd $\mathrm{SO}$ models, `exists_monomial_mem` lifts any permutation of the coordinates that commutes with reversal to an element of `SplitBC.points b n F`. The element is a monomial matrix whose entries are chosen to preserve the form. In the symplectic model the entry in column $y$ is $-1$ when $y$ is a reversed coordinate sent to a first coordinate, and $1$ otherwise. In the odd orthogonal model every entry is the sign of the permutation, which makes the determinant $1$. The membership test is `mem_points_of`. `exists_semiconj_signed` combines the two steps.
* For $\mathrm{SO}_{2m+2}$ the permutation matrix with all entries $1$ preserves the antidiagonal form (`SelfDualBlocks.monomial_transpose_mul_mul`). So it lies in $\mathrm{O}_{2m+2}(\mathbb C)$ (`mem_evenO_of`). Its determinant is the sign of the permutation. `sign_signedPerm_sp` computes that sign as $(-1)^{\#\{i:\varepsilon_i\}}$, by transporting the permutation along `pairCoord`. That map identifies the $2k$ coordinates with `Fin k × Bool`, where the permutation becomes a product of $\sigma$ on both copies and a swap in each inverted pair. So the matrix lies in $\mathrm{SO}_{2m+2}(\mathbb C)$ when the number of inversions is even (`mem_evenSO_of`). `exists_even_semiconj` records both conclusions.

`conjugateIn_of_semiconj` turns a semiconjugacy $g\,\varphi'(z)=\varphi(z)\,g$ with $g\in K$ into `ConjugateIn K φ φ'`, using $g^{-1}$.
