# The standard Levi product in a quasi-split unitary group

Work in `Langlands.Endoscopy.QuasiSplitUnitary.Levi`. Let $L/K$ be a field extension with an automorphism $\sigma$ over $K$ satisfying $\sigma^2=1$. Write $G_d$ for `groupOf σ d` in [UnitaryParabolic](UnitaryParabolic.md), with signed antidiagonal form $J''_d$. For the unitary case take $L=E$, $K=F$ and the nonidentity automorphism of a quadratic extension.

The index `b : SplitBC.Family` specifies only the dimension $d$, either $2n$ for `.sp` or $2n+1$ for `.oddSO`. A standard flag is indexed by `c : EvenOrthogonal.Cuts n`. For the cuts $e_1<\cdots<e_t$, put $e_0=0$, $r=e_t$ (zero for the empty flag) and $m_j=e_j-e_{j-1}$. Then `subgroup σ b c` is the pullback of the block diagonal subgroup for `SplitBC.cutLabel b c` along the inclusion of $G_d$ in $\mathrm{GL}_d(L)$. This is the Levi subgroup in `QuasiSplitUnitary.semidirect`.

`productEquiv σ hσ b c` gives an isomorphism

$$
\left(\prod_{j=1}^t \mathrm{GL}_{m_j}(L)\right)\times G_{d-2r}
\;\longrightarrow\; \texttt{subgroup }\sigma\ b\ c.
$$

Here `hσ` proves $\sigma^2=1$. The product over `c.ends` is `c.Blocks L`, with one factor of size `c.width k` at each cut `k`. In increasing order of cuts the widths correspond to $k_t,\ldots,k_1$ in the notation of AGIKMS §1.10. The middle dimension is `SplitBC.size b (n - c.last)`. The construction includes empty flags and zero-dimensional middle blocks.

## Matrices and inverse maps

The coordinates are zero-based. Put $\bar x=d-1-x$ and $s=e_{j-1}$. For an input $((a_j)_j,h)$, `insertBlocks` gives a block diagonal matrix $g$ with entries

$$
\begin{aligned}
g_{s+i,s+\ell} &= (a_j)_{i\ell},\\
g_{r+x,r+y} &= h_{xy},\\
g_{\overline{s+i},\overline{s+\ell}} &=
 (-1)^{\overline{s+i}}(-1)^{\overline{s+\ell}}\,\sigma((a_j^{-1})_{\ell i}).
\end{aligned}
$$

These are `insertBlocks_left`, `insertBlocks_middle` and `insertBlocks_right`. The reflected indices run backwards in the ambient basis. Both signs come from the form in that basis. The calculation uses no change of basis or division by two.

For this construction the middle block can initially be any invertible matrix. `assemble` takes the rows of nonpositive label from `SplitBC.LeviBlocks.leviHom` and the rows of positive label from its `glTwist`. Both matrices are block diagonal. Each nonzero summand in a product uses the same row label for both factors, so this choice is multiplicative. The twist exchanges the outer blocks and squares to the identity. On the middle, reversal commutes with translating the indices by $r$, and the two extra factors $(-1)^r$ cancel (`twist_middle`). Consequently `insertBlocks_mem_iff` gives $g\in G_d$ exactly when $h\in G_{d-2r}$ by the fixed-point characterization of the group.

`extract` takes the initial and middle blocks of a Levi element and its inverse via `SplitBC.LeviBlocks.blockUnits`. The inverse blocks are valid because both matrices are block diagonal. `insertBlocks_extract` recovers the whole element, using the fixed-point equation for the reflected blocks. In particular the extracted middle block is in the smaller group (`extract_mem`). In the other direction `extract_embed` follows by reading off the two unreflected parts.

## Topology

For $L$ a topological ring and `hc : Continuous σ`, `continuousProductEquiv σ hσ b c hc` upgrades the isomorphism to one of topological groups. Each matrix entry is continuous by `continuous_leviHom` and `continuous_glTwist`. Inverse matrix entries are continuous by multiplicativity and inversion in the source. Extraction uses submatrices of the matrix and its inverse, which are continuous in the topology on units. The hypotheses impose no restriction on ramification or residue characteristic.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.1–1.2 pp. 16–17 for the fields and standard parabolics, §1.10 p. 29 for the Levi product and Appendix A.3 p. 142 for the unitary group and upper triangular Borel. The entry formulas and topological equivalence are derived here from these conventions.
