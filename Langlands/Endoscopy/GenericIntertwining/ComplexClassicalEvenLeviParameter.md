# Parameters through standard Levi subgroups of the split even special orthogonal groups

This module is the analogue of `ComplexClassicalLeviParameter` for the split groups $\mathrm{SO}_{2m+2}(\mathbb C)$. These are the even orthogonal classical groups of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.2–1.3 (`agikms-2410-13504-v3-pdf`). The dual group of $\mathrm{SO}_{2m+2}$ is again $\mathrm{SO}_{2m+2}(\mathbb C)$. The module proves that the diagonal parameter of a torus character is the image of the diagonal parameters of its restrictions under the block embedding of a standard Levi subgroup $\prod_k\mathrm{GL}_{\mathrm{width}\,k}\times\mathrm{SO}_{2m'+2}$. It deduces that block parameters conjugate to these restrictions give a parameter of $I(\chi)$.

Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`, and everything is proved. No new statement is introduced. Notation follows the imported modules:

* `evenSO m true ℂ` is the split group $\mathrm{SO}_{2m+2}(\mathbb C)$. It is the group of matrices on the coordinates `SplitBC.Index .sp (m + 1)` of determinant $1$ that preserve the antidiagonal form `evenForm m`.
* `evenParameter m χ` is the diagonal parameter $z\mapsto\operatorname{diag}(\chi_1(z),\dots,\chi_{m+1}(z),\chi_{m+1}(z)^{-1},\dots,\chi_1(z)^{-1})$.
* `IsEvenParameter m π φ` says that $\varphi$ is a parameter of $\pi$. It asks for unitary character data `d` with $\pi\simeq I(\chi_d)$ and for $\varphi$ conjugate in $\mathrm{SO}_{2m+2}(\mathbb C)$ to `evenParameter m (dataCharacter d)`.
* The cuts `c : EvenOrthogonal.Cuts (m + 1)`, the block coordinates, `glParameter`, `blockCharacter` and `residualCharacter` come from `ComplexClassicalLeviParameter`. The block matrices `SplitBC.LeviBlocks.leviHom .sp c ℂ` come from the Library module `Langlands.Endoscopy.Classical.SplitBCLeviProof`.

## The split symmetric form in every rank

* `splitForm N` is the antidiagonal matrix of ones on `SplitBC.Index .sp N`. It is the Gram matrix of the split symmetric form in dimension $2N$, and `splitForm (m + 1)` is `evenForm m` (`splitForm_succ`).
* `splitForm_mul_apply` and `transpose_mul_splitForm_apply` compute the entries $(JM)_{xy}=M_{\bar x y}$ and $(M^{\mathsf T}J)_{xy}=M_{\bar y x}$. Here $\bar x$ is the reversed coordinate `x.rev`.
* `PreservesSplit g` is the entry condition $g_{\bar x y}=(g^{-1})_{\bar y x}$ for all $x,y$. `preservesSplit_iff` shows that it is equivalent to $g^{\mathsf T}Jg=J$. Indeed both are equivalent to $Jg=(g^{-1})^{\mathsf T}J$.
* `mem_evenSO_iff_preservesSplit`: $g\in\mathrm{SO}_{2m+2}(\mathbb C)$ if and only if `PreservesSplit g` holds and $\det g=1$.
* `preservesSplit_leviHom`: let $h$ satisfy the entry condition. Then the block matrix `leviHom .sp c ℂ (a, h)` satisfies it for every family `a` of $\mathrm{GL}$ blocks. The proof compares the entries at the positions `cellPos c u` and `cellPos c v`, and reverses coordinates by `cellPos_swap`. At a block position the condition holds because the mirrored block is the inverse transpose of the block, and at a middle position it is the condition on $h$. All other entries vanish on both sides. This is the computation of the Library theorem `twist_leviHom`, with the split symmetric form in place of the forms of `SplitBC`.

## Change of rank

For cuts with residual rank $(m+1)-\mathrm{last}=m'+1$, the residual block of `leviHom` is indexed by `SplitBC.Index .sp (m + 1 - c.last)`, and `evenSO m'` lives on `SplitBC.Index .sp (m' + 1)`. `castGL h` identifies the two general linear groups along `h : N = N'`. `castGL_diagonal`, `preservesSplit_castGL` and `det_castGL` show that it preserves diagonal elements, the entry condition and the determinant.

## The block embedding of the Levi subgroup

Fix `c : EvenOrthogonal.Cuts (m + 1)` and `hm : m + 1 - c.last = m' + 1`.

* `leviHom_mem_evenSO`: the block matrix of a family of $\mathrm{GL}$ blocks and of an element of $\mathrm{SO}_{2m'+2}(\mathbb C)$ lies in $\mathrm{SO}_{2m+2}(\mathbb C)$. The form condition comes from `preservesSplit_leviHom`. The determinant is that of the residual block, by the Library theorem `det_leviHom`.
* `evenLeviEmbedding c hm : c.Blocks ℂ × evenSO m' true ℂ →* evenSO m true ℂ` is the resulting block embedding (`coe_evenLeviEmbedding`).
* `evenResidualCharacter c hm χ` is the residual restriction of $\chi$, indexed by `Fin (m' + 1)`. `IsUnitary.evenResidualCharacter` shows that it is unitary when $\chi$ is.
* `evenLeviParameter c hm φ ψ` is the parameter $z\mapsto\iota((\varphi_k(z))_k,\psi(z))$, where $\iota$ is `evenLeviEmbedding c hm` (`coe_evenLeviParameter`).
* `evenLeviParameter_evenParameter`: the image of the parameters `glParameter (blockCharacter c χ k)` and `evenParameter m' (evenResidualCharacter c hm χ)` is `evenParameter m χ`. This is `leviHom_diagonal` of `ComplexClassicalLeviParameter` at $t=$ `torusValue χ z`, after `castGL_diagonal`.
* `conjugateIn_evenLeviParameter`: suppose each $\varphi'_k$ is $\mathrm{GL}$-conjugate to $\varphi_k$ by $g_k$, and $\psi'$ is conjugate to $\psi$ by $h\in\mathrm{SO}_{2m'+2}(\mathbb C)$. Then the two images are conjugate by `leviHom .sp c ℂ (g, castGL hm.symm h)`, an element of $\mathrm{SO}_{2m+2}(\mathbb C)$.

## Parameters through the Levi subgroup

* `isEvenParameter_evenLeviParameter`: let $\pi\simeq I(\chi_d)$ with $\chi_d$ unitary. Assume that each block parameter $\varphi_k$ is $\mathrm{GL}$-conjugate to the diagonal parameter of the restriction of $\chi_d$ to the block of $k$. Assume also that $\psi$ is conjugate in $\mathrm{SO}_{2m'+2}(\mathbb C)$ to the diagonal parameter of the residual restriction. Then `evenLeviParameter c hm φ ψ` is a parameter of $\pi$, with witness `d`.
* `isEvenParameter_evenLeviParameter_of_isEvenParameter` takes the residual parameter as a parameter of a representation $\pi'\simeq I(\chi_{d'})$ of $\mathrm{SO}_{2m'+2}(\mathbb C)$, where the character of $d'$ is the residual restriction of $\chi_d$. Under `EvenPrincipalSeriesDisjointStatement m'` of `ComplexClassicalTemperedStatements`, two parameters of $\pi'$ are $\mathrm{SO}_{2m'+2}(\mathbb C)$-conjugate (`IsEvenParameter.conjugateIn`), and the previous theorem applies.

## Scope

The theorems are statements about parameters. On the representation side, the parabolic induction from the standard parabolic subgroup of the cuts of the principal series of the blocks and of $\pi'\simeq I(\chi_{d'})$ is $I(\chi_d)$ by induction in stages. This module does not formalize that identification. It assumes $\pi\simeq I(\chi_d)$ directly. The residual factor has rank $m'+1\ge1$. For $m'=0$ it is the torus $\mathrm{SO}_2(\mathbb C)$. The Levi subgroups $\prod_k\mathrm{GL}_{\mathrm{width}\,k}$ without an orthogonal factor, where $\mathrm{last}=m+1$, are not treated.
