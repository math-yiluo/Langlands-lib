# Compatibilities of the parameters of the complex classical groups

This module proves three compatibilities of the bounded Langlands parameters that `ComplexClassicalTemperedParameter` attaches to irreducible unitary tempered representations of $\mathrm{Sp}_{2n}(\mathbb C)$, $\mathrm{SO}_{2n+1}(\mathbb C)$ and split $\mathrm{SO}_{2m+2}(\mathbb C)$. These are the complex classical groups of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2–1.3, printed pp. 16–17 (`agikms-2410-13504-v3-pdf`). The three compatibilities are:

* **Weyl lifts.** Signed permutations of the characters give parameters of the same representation.
* **Twists.** A product of unitary characters gives the product of the torus parameters.
* **The outer reflection of $\mathrm{SO}_{2m+2}$.** Composing a representation with conjugation by an element of $\mathrm O_{2m+2}(\mathbb C)\setminus\mathrm{SO}_{2m+2}(\mathbb C)$ conjugates its parameter by the same element.

The module also contains one new statement, `EvenReflectionStatement`. It is stated as a `Prop`-valued definition and enters only as a hypothesis. Everything else is proved.

Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`. Notation follows the imported modules:

* `b : SplitBC.Family` is `.sp` or `.oddSO`.
* `dataCharacter d` is the torus character $\chi=(\chi_1,\dots,\chi_n)$ of a tuple `d` of `ComplexCharacterData`.
* `bcPrincipalSeries b d` and `evenPrincipalSeries m d` are the normalized principal series $I(\chi)$.
* `dualParameter b χ` and `evenParameter m χ` are the diagonal parameters $z\mapsto\operatorname{diag}(\chi_1(z),\dots,\chi_n(z),[1],\chi_n(z)^{-1},\dots,\chi_1(z)^{-1})$.
* `IsBCParameter b π φ` and `IsEvenParameter m π φ` say that $\varphi$ is a parameter of $\pi$.

## Weyl conjugation

`WeylRelated χ χ'` says that $\chi'_i=\chi_{\sigma(i)}^{\pm1}$ for a permutation $\sigma$ and a choice of signs. `EvenWeylRelated` asks in addition for an even number of inversions, which is the Weyl group of type $D$.

* `IsUnitary.of_weylRelated`: a Weyl conjugate of a unitary character is unitary, since $\lVert u^{-1}\rVert=\lVert u\rVert^{-1}$.
* `EvenWeylRelated.weylRelated` forgets the parity condition.
* `isBCParameter_of_weylRelated`: assume `BCPrincipalSeriesWeylStatement b n` of `ComplexClassicalTemperedStatements`. Then for unitary $\chi$ and Weyl-related $\chi'$, the diagonal parameter of $\chi'$ is a parameter of $I(\chi)$. The witness is the character data `d'`: the statement gives the unitary equivalence $I(\chi)\simeq I(\chi')$, and the conjugating element is $1$.
* `isEvenParameter_of_evenWeylRelated` is the same for $\mathrm{SO}_{2m+2}$, with `EvenPrincipalSeriesWeylStatement m` and `EvenWeylRelated`.

## Products and inverses of characters

* `ComplexCharacterData.mul d e` is the character $z\mapsto\chi_d(z)\chi_e(z)$ as `ComplexCharacterData`, with weight $k_d+k_e$ and exponent $s_d+s_e$. The defining equation $\chi(z)=(z/\lVert z\rVert)^k\lVert z\rVert^{2s}$ follows from $u^{k+k'}=u^ku^{k'}$ for $u\neq0$ and $r^{2(s+s')}=r^{2s}r^{2s'}$ for $r=\lVert z\rVert\neq0$.
* `ComplexCharacterData.inverse d` is $z\mapsto\chi_d(z)^{-1}$, with weight $-k$ and exponent $-s$.
* `dataCharacter_mulData`: the torus character of the coordinatewise product is the product of the torus characters.
* `IsUnitary.mul`: products of unitary characters are unitary.
* `torusValue_mul`, `bcParameter_mul` and `evenParameter_mul`: the diagonal parameter of $\chi\chi'$ is the pointwise product of the diagonal parameters of $\chi$ and $\chi'$, since the diagonal embedding is a homomorphism.
* **Twists.** `isBCParameter_mulData` and `isEvenParameter_mulData`: for unitary $\chi$ and $\eta$, the diagonal parameter of $\chi\eta$ is a parameter of $I(\chi\eta)$. This is the case $I(\chi)$ of `isBCParameter_bcPrincipalSeries` and `isEvenParameter_evenPrincipalSeries`. Combined with `bcParameter_mul`, this parameter is the product of the parameters of $I(\chi)$ and $I(\eta)$.

## The outer reflection of $\mathrm{SO}_{2m+2}(\mathbb C)$

The group $\mathrm{SO}_{2m+2}(\mathbb C)$ (`ClassicalForm.evenSO m true ℂ`) preserves the antidiagonal form `evenForm m` on $\mathbb C^{2m+2}$. `ClassicalForm.evenO m true ℂ` is the full orthogonal group. AGIKMS (§1.2, printed p. 17) fix an element $\epsilon$ in the normalizer of the diagonal torus and the Borel subgroup in $\mathrm O_{2n}$, not in $\mathrm{SO}_{2n}$, with $\epsilon^2=1$. They identify $\mathrm O_{2n}$ with $\mathrm{SO}_{2n}\rtimes\langle\epsilon\rangle$. Here that element is the permutation matrix that exchanges the two middle basis vectors.

* `pullback π f hf` is the representation $g\mapsto\pi(f(g))$ on the same space, for a continuous endomorphism $f$ of the group. Continuity of the action is that of $(g,x)\mapsto\pi(f(g))x$. `pullback_action` unfolds it.
* `IsUnitaryEquivalent.pullback`: unitary equivalence is preserved by pullback. The same isometry intertwines. The two representations may live in different universes.
* `lastSign m` marks the last of the $m+1$ coordinates. `card_lastSign`: it marks exactly one coordinate.
* `outerReflection m` is the monomial matrix of the signed permutation `signedPerm .sp 1 (lastSign m)` with all coefficients $1$. The positions are `Fin (2m+2)`. For $j\le m$, position $j$ carries the weight $t_j$ and position $2m+1-j$ carries $t_j^{-1}$. This permutation exchanges the two middle positions $m$ and $m+1$.
* `outerReflection_form` and `outerReflection_mem`: $\theta^{\mathsf T}J\theta=J$, so $\theta\in\mathrm O_{2m+2}(\mathbb C)$. This uses `monomial_transpose_mul_mul`: the permutation commutes with the reversal of indices.
* `det_outerReflection` and `outerReflection_not_mem`: $\det\theta=-1$, so $\theta\notin\mathrm{SO}_{2m+2}(\mathbb C)$. The determinant of a monomial matrix is the sign of the permutation times the product of the coefficients. The sign of the signed permutation is $(-1)^{\#\text{inversions}}=-1$ (`sign_signedPerm_sp`, `card_lastSign`).
* `conj_mem_evenSO`: $\mathrm{SO}_{2m+2}(\mathbb C)$ is normalized by $\mathrm O_{2m+2}(\mathbb C)$, since conjugation preserves the determinant.
* `outerReflection_semiconj`, `signedTorus_lastSign_involutive` and `outerReflection_conj_diagonal`: $\theta\operatorname{diag}(t)\theta^{-1}=\operatorname{diag}(t')$, where $t'$ is $t$ with the last coordinate inverted. The first follows from `monomial_mul_diagonal`. The second says that inverting the last coordinate twice is the identity.
* `evenReflect m` is the automorphism $g\mapsto\theta g\theta^{-1}$ of $\mathrm{SO}_{2m+2}(\mathbb C)$, as a monoid homomorphism. `coe_evenReflect` unfolds it, and `continuous_evenReflect` proves it continuous. Conjugation by an element of $\mathrm O_{2m+2}\setminus\mathrm{SO}_{2m+2}$ induces the nontrivial outer automorphism of $G=\mathrm{SO}_{2m+2}(\mathbb C)$. The same matrix also acts on the dual group $\widehat G=\mathrm{SO}_{2m+2}(\mathbb C)$.
* `reflectData m d` replaces the last character by its inverse.
  * `dataCharacter_reflectData` and `weylRelated_reflectData`: it is Weyl related to `d`, with $\sigma=1$ and one inversion, an odd number.
  * `evenParameter_reflectData`: the diagonal parameter of `reflectData m d` is $\theta\varphi_\chi\theta^{-1}$. Combine `torusValue_signed` with `outerReflection_conj_diagonal`.
* `reflectParameter m φ` is $\theta\varphi\theta^{-1}$. `conjugateIn_reflectParameter`: it is conjugate to $\varphi$ in $\mathrm O_{2m+2}(\mathbb C)$.

### The reflection statement

`EvenReflectionStatement m`: for every tuple `d` with unitary characters, the composite of $I(\chi)$ with conjugation by $\theta$ (`pullback (evenPrincipalSeries m d) (evenReflect m) _`) is unitarily equivalent to $I(\chi^\theta)$ (`evenPrincipalSeries m (reflectData m d)`). Here $\chi^\theta$ is $\chi$ with the last character inverted.

This is transport of structure along the automorphism $\theta(\cdot)\theta^{-1}$, and it is not proved here. The automorphism preserves the data from which $I(\chi)$ is built:

* It preserves the upper triangular Borel subgroup of $\mathrm{SO}_{2m+2}(\mathbb C)$. In an upper triangular element the entry in the two middle positions vanishes, because the weight $2e_{m+1}$ is not a root of type $D_{m+1}$. So exchanging the middle rows and columns keeps the matrix upper triangular.
* It preserves the diagonal torus, where it acts by inverting the last coordinate (`outerReflection_conj_diagonal`). So $\chi\circ\theta(\cdot)\theta^{-1}=\chi^\theta$ on the torus. The modulus character is preserved because the automorphism maps the Borel subgroup to itself.
* It preserves the maximal compact subgroup $\mathrm{SO}_{2m+2}(\mathbb C)\cap\mathrm U_{2m+2}$, because $\theta$ is a real permutation matrix.

In the induced picture, $f\mapsto f\circ\theta(\cdot)\theta^{-1}$ maps the space of $I(\chi)$ isometrically onto that of $I(\chi^\theta)$ and intertwines the composite of $I(\chi)$ with the automorphism with $I(\chi^\theta)$. The normalization of Haar measure on the compact subgroup is invariant under the automorphism. For $m=0$, $\mathrm{SO}_2(\mathbb C)$ is the torus itself, and the statement compares the characters $\chi\circ\theta(\cdot)\theta^{-1}$ and $\chi^{-1}$ of $\mathbb C^\times$.

### Compatibility with the outer reflection

`IsEvenParameter.reflect`: assume `EvenReflectionStatement m`. If $\varphi$ is a parameter of $\pi$, then $\theta\varphi\theta^{-1}$ is a parameter of $\pi\circ\theta(\cdot)\theta^{-1}$. The proof works as follows:

1. Write $\pi\simeq I(\chi)$ and $\varphi=g\varphi_\chi g^{-1}$.
2. `IsUnitaryEquivalent.pullback` and the statement give $\pi\circ\theta(\cdot)\theta^{-1}\simeq I(\chi^\theta)$. The characters $\chi^\theta$ are unitary by `IsUnitary.of_weylRelated`.
3. The conjugating element is $\theta g\theta^{-1}\in\mathrm{SO}_{2m+2}(\mathbb C)$. By `evenParameter_reflectData`, $\theta\varphi\theta^{-1}=(\theta g\theta^{-1})\,\varphi_{\chi^\theta}\,(\theta g\theta^{-1})^{-1}$.

By `conjugateIn_reflectParameter`, the parameters $\varphi$ of $\pi$ and $\theta\varphi\theta^{-1}$ of $\pi\circ\theta(\cdot)\theta^{-1}$ are conjugate in $\mathrm O_{2m+2}(\mathbb C)$. By `IsEvenParameter.conjugateIn_orthogonal` of `ComplexClassicalTemperedParameter`, under the disjointness statement, any two parameters of one representation are conjugate in $\mathrm O_{2m+2}(\mathbb C)$. So the two representations have parameters in the same $\mathrm O_{2m+2}(\mathbb C)$-orbit, as for the parameters of AGIKMS for $\mathrm O_{2n}$.
