# Parameters through standard Levi subgroups of the complex classical groups

This module relates the bounded Langlands parameters of `ComplexClassicalTemperedParameter` to the standard Levi subgroups of $\mathrm{Sp}_{2n}(\mathbb C)$ and $\mathrm{SO}_{2n+1}(\mathbb C)$. For every torus character $\chi$, the diagonal Weil homomorphism is the image under the dual Levi embedding of the diagonal homomorphisms of its block and residual restrictions. When $\chi$ is unitary and equals `dataCharacter d`, assembling blockwise conjugate homomorphisms in `dualFamily b` gives a parameter of the principal series $I(\chi)$.

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`), §§1.2–1.3, pp. 16–17, sets the conventions for groups, parabolics and representations. Section 1.5, pp. 19–20, describes bounded parameters up to dual-group conjugacy and the tempered specialization with trivial last $\mathrm{SL}_2$. Section 2.5, p. 44, writes the Levi as a product of general linear groups and a classical residual factor and specifies the tempered inducing data.

Everything is in the namespace `Langlands.Endoscopy.GenericIntertwining.ComplexClassical`, and everything is proved. No new statement is introduced. Notation follows the imported modules:

* `b : SplitBC.Family` is `.sp` or `.oddSO`, and `points b n ℂ` is the group $G_n(\mathbb C)$ of that family.
* `TorusCharacter n` is a tuple $\chi=(\chi_1,\dots,\chi_n)$ of continuous characters of $W_{\mathbb C}=\mathbb C^\times$.
* `bcParameter b χ` is the diagonal parameter $z\mapsto\operatorname{diag}(\chi_1(z),\dots,\chi_n(z),[1],\chi_n(z)^{-1},\dots,\chi_1(z)^{-1})$, and `dualParameter b χ` is the same parameter with values in the dual group, the group of `dualFamily b`.
* `IsBCParameter b π φ` says that $\varphi$ is a parameter of $\pi$. It asks for unitary character data `d` with $\pi\simeq I(\chi_d)$ and for $\varphi$ conjugate in the dual group to the diagonal parameter of $\chi_d$.

## Cuts and Levi subgroups

The standard Levi subgroups come from the Library module `Langlands.Endoscopy.Classical.SplitBCLeviProof` (namespace `SplitBC.LeviBlocks`). A set of cuts `c : EvenOrthogonal.Cuts n` divides the first `c.last` torus coordinates into consecutive blocks. The block of `k ∈ c.ends` starts at `c.start k` and has `c.width k` coordinates. The remaining `n - c.last` coordinates are the residual ones. The Levi subgroup of the cuts is
$$M_c\cong\prod_{k}\mathrm{GL}_{\mathrm{width}\,k}\times G_{n-\mathrm{last}}.$$
The Library gives this isomorphism as `leviEquiv c : (c.Blocks F × points b (n - c.last) F) ≃ₜ* leviM b c F`. Its underlying homomorphism `leviHom b c F` puts the block $g_k$ at the rows and columns of the block of `k`, puts the inverse transpose of $g_k$ (in reversed coordinates) at the mirrored position, and puts the matrix of the smaller group in the middle. Its entries are described in coordinates `Coord b c` by `leviHom_apply`.

## Coordinates and weights

* `blockCoord c k i` is the torus coordinate $\mathrm{start}(k)+i$ of the $i$-th coordinate of the block of $k$. `residualCoord c j` is the coordinate $\mathrm{last}+j$.
* `blockPos_eq_row`, `middlePos_row` and `middlePos_rev_row` identify the positions of `SplitBC.LeviBlocks` with the rows of these coordinates.
* `weight_blockPos`, `weight_rev_blockPos` and `weight_middlePos` compute the diagonal weights at these positions. At the position of `blockCoord c k i` the weight is $t_{\mathrm{blockCoord}(k,i)}$, and at the mirrored position it is the inverse. At a middle position the weight is the weight in the smaller group of the residual coordinates of $t$. This includes the middle coordinate $1$ of $\mathrm{SO}_{2n+1}$.

## General linear blocks

* `glDiagonal w : (Fin w → Fˣ) →* GL_w(F)` is `Langlands.GeneralLinear.Iwasawa.diagonalUnits` with the dimension explicit. The matrix formula is `coe_glDiagonal`.
* `glParameter χ` is the diagonal Weil homomorphism $z\mapsto\operatorname{diag}(\chi_1(z),\dots,\chi_w(z))$ for any tuple of continuous characters, with `coe_glParameter`.

Knapp, *Local Langlands correspondence: the archimedean case*, Proc. Sympos. Pure Math. 55, Part 2 (1994), §4, (4.1)–(4.5) and Theorems 4–5, printed pp. 405–406 (`knapp-1994-archimedean-llc`), orders the characters by decreasing real part of the exponent, allowing ties. His correspondence pairs their direct sum with the unique irreducible quotient $J$ of the ordered normalized principal series. For unitary inducing characters the principal series is irreducible, so the sum is its parameter. This module uses only the homomorphism and conjugacy in $\mathrm{GL}_w(\mathbb C)$. It does not formalize the general linear representations.

## Restriction and assembly of torus characters

* `blockCharacter c χ k` and `residualCharacter c χ` restrict $\chi$ to the block of $k$ and to the residual coordinates. `IsUnitary.blockCharacter` and `IsUnitary.residualCharacter` show that restrictions of unitary characters are unitary.
* `cellOf c x hx` is the block and the position in it of a coordinate $x<\mathrm{last}$, chosen from `exists_blockPos`. `blockCoord_cellOf` and `cellOf_blockCoord` show that it inverts `blockCoord`.
* `assembleCharacter c χ χ'` is the torus character with block restrictions $\chi_k$ and residual restriction $\chi'$. `blockCharacter_assembleCharacter` and `residualCharacter_assembleCharacter` recover the parts, and `assembleCharacter_restrict` reassembles a character from its restrictions. Every family of block characters together with a residual character therefore comes from exactly one torus character.

## The block embedding of the dual Levi subgroup

* `leviHom_diagonal`: for $t\in(F^\times)^n$, `leviHom` applied to the diagonal blocks $\operatorname{diag}(t_{\mathrm{blockCoord}(k,\cdot)})$ and to the diagonal element of the smaller group with the residual coordinates of $t$ is the diagonal element `diagonal b t`. The proof compares entries at each pair of positions `cellPos c u`, `cellPos c v`. Both sides vanish off the diagonal. On the diagonal, the weights are those of the previous section.
* `leviEmbedding c b` is the composite of `leviEquiv c` with the inclusion of `leviM b c ℂ`, a homomorphism `c.Blocks ℂ × points b (n - c.last) ℂ →* points b n ℂ`. Its underlying matrix is `leviHom` (`coe_leviEmbedding`).
* `leviParameter c b φ ψ` is the parameter $z\mapsto\iota((\varphi_k(z))_k,\psi(z))$ of a family $\varphi_k:W_{\mathbb C}\to\mathrm{GL}_{\mathrm{width}\,k}(\mathbb C)$ and of $\psi:W_{\mathbb C}\to G_{n-\mathrm{last}}(\mathbb C)$, where $\iota$ is `leviEmbedding c b` (`coe_leviParameter`).
* `leviParameter_bcParameter`: the image of the block parameters `glParameter (blockCharacter c χ k)` and the residual parameter `bcParameter b (residualCharacter c χ)` is `bcParameter b χ`. This follows from `leviHom_diagonal` at $t=$ `torusValue χ z`.
* `conjugateIn_leviParameter`: if each $\varphi'_k$ is $\mathrm{GL}$-conjugate to $\varphi_k$ by $g_k$, and $\psi'$ is conjugate to $\psi$ by $h$ in the smaller group, then the two images are conjugate by `leviHom b c ℂ (g, h)`. This element lies in the group by `leviHom_mem_points_iff`.

## Parameters through the Levi subgroup

Both theorems are applied in the dual group, the family `dualFamily b`.

* `isBCParameter_leviParameter`: let $\pi\simeq I(\chi_d)$ with $\chi_d$ unitary. Assume that each block parameter $\varphi_k$ is $\mathrm{GL}$-conjugate to the diagonal parameter of the restriction of $\chi_d$ to the block of $k$. Assume also that $\psi$ is conjugate in the smaller dual group to the diagonal parameter of the residual restriction of $\chi_d$. Then `leviParameter c (dualFamily b) φ ψ` is a parameter of $\pi$. The witness is `d` itself, and the conjugacy comes from `conjugateIn_leviParameter` and `leviParameter_bcParameter`.
* `isBCParameter_leviParameter_of_isBCParameter` gives the residual parameter as a parameter of a representation $\pi'$ of the smaller group, with $\pi'\simeq I(\chi_{d'})$ for data $d'$ whose character is the residual restriction of $\chi_d$. Under `BCPrincipalSeriesDisjointStatement b (n - c.last)` of `ComplexClassicalTemperedStatements`, two parameters of $\pi'$ are conjugate (`IsBCParameter.conjugateIn`). So $\psi$ is conjugate to the diagonal parameter of the residual restriction, and the previous theorem applies.

## Scope

The theorems are statements about parameters. On the representation side, the parabolic induction $\operatorname{Ind}_{P_c}(\tau\boxtimes\pi')$ from the standard parabolic subgroup of the cuts, where $\tau$ is the principal series of $\prod_k\mathrm{GL}_{\mathrm{width}\,k}(\mathbb C)$ induced from the block characters and $\pi'\simeq I(\chi_{d'})$, is $I(\chi_d)$ by induction in stages. This module does not formalize that identification. It assumes $\pi\simeq I(\chi_d)$ directly, so the theorems apply to any $\pi$ with that property. The module covers the families $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$ and does not treat the Levi subgroups of the even special orthogonal groups.
