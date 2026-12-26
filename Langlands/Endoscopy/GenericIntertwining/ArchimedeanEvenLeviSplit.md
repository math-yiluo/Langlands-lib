# The split part of archimedean even orthogonal Levi subgroups in block coordinates

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), write a
standard Levi subgroup of a classical group as
$$M = \mathrm{GL}_{n_1}(E)\times\cdots\times\mathrm{GL}_{n_r}(E)\times G_0$$
and (§1.3) define $H_M \colon M \to \mathfrak a_M$ by
$|\chi(m)|_F = e^{\langle H_M(m), \chi\rangle}$ for rational characters $\chi$ of $M$, and the
twists $\pi_\lambda(m) = e^{\langle H_M(m), \lambda\rangle}\pi(m)$. The zero Levi subgroup
${}^0M$ is the common kernel of the characters $|\chi|$. For an even special orthogonal group
whose residual group $G_0$ is $\mathrm{SO}_2$, $\mathrm{Rat}(M)$ contains, besides the block
determinants, a character of $G_0$ when $G_0$ is split; then $\mathfrak a_M$ has one direction
more than the number of blocks.

This module makes these identifications explicit for the standard Levi subgroups
$\prod_k \mathrm{GL}_{\mathrm{width}\,k}(K)\times\mathrm{SO}_{2(m-c.\mathrm{last})+2}$ of the
archimedean even special orthogonal groups of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviFactors`: real
$\mathrm{SO}(m+1,m+1)$ (`split = true`, `K = ℝ`), real $\mathrm{SO}(m+2,m)$ (`split = false`,
`K = ℝ`) and complex $\mathrm{SO}_{2m+2}$ (`split = true`, `K = ℂ`), with the flag pair
`specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)` of a cut
`c : EvenOrthogonal.Cuts m` and the block decomposition `evenLeviEquiv c split hp hreal` of that
module. The hypothesis `hreal : split = false → ∀ a : K, star a = a` restricts `split = false`
to `K = ℝ`. Here $|\cdot|$ is the normalized absolute value `localAbs`
($|a| = \|a\|^{[K:\mathbb R]}$), and `d` below is $[K:\mathbb R]$. It is the even orthogonal
counterpart of the module `ArchimedeanLeviSplit` (symplectic and odd orthogonal groups), whose
`labelSplit`, `blockLabel`, `posScalar`, `width_pos` and
`IsHilbertBlockModel.block_action_eq_smul` it uses.

The blocks `k : c.widen.ends` have widths `c.widen.width k` and labels
`SplitBC.LeviBlocks.key c.widen k < 0`; the coordinates of the block `k` carry the label
`key c.widen k`, those of its dual block `-key c.widen k`, and the
$2(m - c.\mathrm{last}) + 2$ middle coordinates the label `0`.

## The residual plane

The residual group is $\mathrm{SO}_2$ exactly when `m - c.last = 0`, that is, when the labels
have exactly two zeros (`IsResidualPlane (cutLabel .sp c.widen)`):
`isResidualPlane_of_residual_eq_zero` proves one direction, and `residual_eq_zero` of
`ArchimedeanEvenLeviFactors` the other, for a `ResidualPlane` structure `D` with axes `D.a`
and `D.a.rev`. For `split = true` the residual group is then $\mathrm{SO}(1,1)$ over
$\mathbb R$ or $\mathrm{SO}_2(\mathbb C)$, both isomorphic to $\mathrm{GL}_1(K)$. Their split
part is nonzero and gives the extra direction of $\mathfrak a_M$. For `split = false` it is the
compact $\mathrm{SO}(2)$, and the Library's `special_scalar` shows that the split part is
then block scalar.

## General lemmas

* `mem_zeroLevi_iff_splitCoord_eq_zero`: for a parabolic pair `P` of a real reductive group,
  an element `z` of the Levi subgroup lies in the zero Levi subgroup if and only if
  `P.splitCoord z = 0` (`ParabolicPair.splitCoord_of_mem`,
  `ParabolicPair.mul_splitPartExp_inv_mem`, `ParabolicPair.splitPartExp_zero`).
* `toUnits_splitPartExp_diagonal`: for a flag pair `P` of a group realized in
  `Matrix (Fin N) (Fin N) K`, the exponential of a split element `X` that is the real diagonal
  matrix with entries `d i` is the diagonal matrix with entries `exp (d i)` (via
  `Matrix.exp_diagonal`).
* `LeviFactor.optionEquiv_mulSingle_none`: the element `h` in the factor `none` of the
  `Option`-indexed family corresponds to `(1, h)`.
* `IsHilbertBlockModel.residual_action_eq_smul`: in a Hilbert block model
  `IsHilbertBlockModel A H e π τ σ` of a nonzero representation `π`, if `e (1, h)` acts on `π`
  by a scalar `c`, then `h` acts on the residual representation `σ` by `c`. This is
  `TensorRealization.factor_action_eq_smul` for the factor `none`.

## Split elements in block coordinates

* `evenBlockSplit c split hp : (c.widen.ends → ℝ) →ₗ[ℝ] (specialFlag …).pair.splitPart`, the
  linear map `x ↦ labelSplit (specialLie m split K hp) (cutLabel .sp c.widen) _
  (blockLabel c.widen x) _`, that is the diagonal matrix with `x k` on the block `k`, `-x k` on
  the dual block and `0` on the middle coordinates (`coe_evenBlockSplit`).
* Facts on a split element `X`: its diagonal is odd under `evenPerm m split`
  (`even_split_diag_odd`, from the Lie algebra equation `FormLie.mem` of `specialLie`); its
  diagonal entries are real (`even_split_diag_re`, from `dagger X = X`); it is diagonal
  (`even_split_isDiag`: for `split = false` by `special_scalar`, for `split = true` by
  `FlagPair.split_diagonal_of_rev`, as `evenPerm m true` is the reflection `i ↦ i.rev`); and
  its diagonal is constant on each label block of nonzero label (`even_split_entry_eq`, from
  `FormLie.split_entry_eq`: the involution `evenPerm` never maps a coordinate of nonzero label
  to a coordinate of the same label). This last fact holds also in the presence of a residual plane. Consequently `X` is
  constant on each block (`even_split_block`) and agrees with `evenBlockSplit` of its entries
  at the first block positions on all block and dual-block cells (`even_split_cell`).
* `evenBlockCoord X k`: the real part of the entry of `X` at the first position of the block
  `k`.
* `split_eq_evenBlockSplit`: without a residual plane of the split form
  (`split = true → ¬IsResidualPlane (cutLabel .sp c.widen)`), every split element `X` equals
  `evenBlockSplit (evenBlockCoord X)`; on the middle coordinates `X` vanishes since its
  diagonal there is both odd and constant (`special_scalar`).
* `planeSplit c hp D`: for a residual plane `D` of split `SO_{2m+2}`, the split element
  `D.direction K`, the diagonal matrix with `1` at `D.a`, `-1` at `D.a.rev` and `0` elsewhere
  (`coe_planeSplit`; membership by `ResidualPlane.direction_mem`).
* `split_eq_evenBlockSplit_add`: with a residual plane `D`, every split element `X` equals
  `evenBlockSplit (evenBlockCoord X) + Re X_{D.a,D.a} • planeSplit D`. So `evenBlockSplit`
  and `planeSplit` together map onto $\mathfrak a_M$.
* Entries: `evenBlockSplit_apply_blockPos` (the entry `x k` at the first position of the block
  `k`), `evenBlockSplit_apply_of_label_eq_zero`, `planeSplit_apply_of_label_ne_zero`,
  `planeSplit_apply_axis` (the entry `1` at `D.a`), `coe_smul_planeSplit`
  (`t • planeSplit D` is the diagonal matrix with entries `t · D.weight i`) and
  `plane_weight_eq_zero_of_label_ne_zero`.
* Injectivity: `evenBlockSplit_eq_zero_iff` (`evenBlockSplit x = 0 ↔ x = 0`) and
  `evenBlockSplit_add_planeSplit_eq_zero_iff`
  (`evenBlockSplit x + t • planeSplit D = 0 ↔ x = 0 ∧ t = 0`).

## The split component and the split coordinate

* `evenLeviEquiv_posScalar`: `evenLeviEquiv c split hp hreal (k ↦ posScalar _ K (x k), 1)` is
  the exponential `splitPartExp (evenBlockSplit c split hp x)`. The proof compares the entries
  of `SplitBC.LeviBlocks.leviHom` in the cell coordinates with the diagonal of
  `toUnits_splitPartExp_labelSplit`, as for `bcLeviEquiv_posScalar`.
* `evenSplitBlock c split hp hreal k`: the label block of the first position of the block `k`,
  as a `FlagPair.SplitBlock`; its scalar condition is `even_split_entry_eq`, its support
  condition `FlagPair.block_of_mem_levi`.
* `evenBlockCoord_splitCoord`: the block coordinates of the split coordinate of
  `evenLeviEquiv c split hp hreal (g, h)` are `log |det g_k| / (d · c.widen.width k)`. The
  proof applies `FlagPair.SplitBlock.splitCoord_apply` to `evenSplitBlock`, whose indices are
  the positions of the block `k` (`exists_blockPos_of_cutLabel`, `blockPos_injective'`) and
  whose determinant is `det g_k` (`leviHom_blockPos`, `Matrix.det_submatrix_equiv_self`).
* `splitCoord_evenLeviEquiv`: without a residual plane of the split form, the split coordinate
  of `(g, h)` is `evenBlockSplit (k ↦ log |det g_k| / (d · c.widen.width k))`.
* `evenLeviEquiv_apply_middlePos`: the entries of `(g, h)` at the middle coordinates
  `middlePos .sp c.widen (resCoord c i)` are the entries `h i j`.
* `splitCoord_evenLeviEquiv_plane`: with a residual plane `D` and the residual coordinate `i`
  with `middlePos .sp c.widen (resCoord c i) = D.a`, the split coordinate of `(g, h)` is
  `evenBlockSplit (k ↦ log |det g_k| / (d · c.widen.width k)) + (log |h_ii| / d) • planeSplit D`.
  The coefficient of `planeSplit D` comes from the Library's `FlagPair.splitCoord_axis`.
* `evenSO_plane_diag_mul`: in `SO(1,1)` (and `SO_2(ℂ)`), written with the antidiagonal form on
  two coordinates, the two diagonal entries have product `1`: the off-diagonal entries vanish
  (`evenSO_plane_apply_of_ne` of `ArchimedeanEvenLeviFactors`) and the determinant is `1`.

## The zero Levi subgroup

* `evenLeviEquiv_mem_zeroLevi_iff`: `evenLeviEquiv c split hp hreal (g, h)` lies in the zero
  Levi subgroup if and only if `|det g_k| = 1` for every `k` and, when `split = true` and
  `m - c.last = 0`, every diagonal entry of `h` has absolute value `1`. The proof uses
  `mem_zeroLevi_iff_splitCoord_eq_zero`, the two formulas for the split coordinate, the
  injectivity statements above, `localAbs_pos` and, in the plane case, `localAbs_mul` with
  `evenSO_plane_diag_mul`; a residual plane is obtained from `ResidualPlane.nonempty_of_even`.

## Reconstruction from the zero Levi subgroup

Let `π` be a Hilbert representation of the Levi subgroup on which the split part acts by
`exp ξ` (`SmoothModel.Component.SplitAction π ξ`), for a complex linear form `ξ` on the split
part. For irreducible unitary `π`, `SmoothModel.Component.exists_splitAction` gives such a `ξ`
with imaginary values.

* `apply_evenBlockSplit`: `ξ (evenBlockSplit x) = ∑_k x k · ξ (evenBlockSplit (Pi.single k 1))`.
* `even_action_eq`: without a residual plane of the split form, the action of `(g, h)` on `π`
  is `exp (∑_k (log |det g_k| / (d · c.widen.width k)) · ξ (evenBlockSplit (Pi.single k 1)))`
  times the action of its zero Levi part `zeroLeviPart` on the restriction
  `SmoothModel.Component.onZero π` (`SplitAction.action` with `splitCoord_evenLeviEquiv`).
* `even_action_eq_plane`: with a residual plane `D` and `i` as above, the exponent has the
  additional term `(log |h_ii| / d) · ξ (planeSplit D)`.
* `even_block_action`: for nonzero `π` with a Hilbert block model
  `IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) π τ σ`, the scalar
  `posScalar (c.widen.width k) K t` acts on `τ k` by
  `exp (t · ξ (evenBlockSplit (Pi.single k 1)))`, the central character of the block
  representation on the positive scalars. It holds with or without a residual plane.
* `planeResidual c hp hreal D t`: the residual component of `exp (t • planeSplit D)`, defined
  through `(evenLeviEquiv c true hp hreal).symm`. `evenLeviEquiv_symm_planeExp_fst` shows that
  the block components are trivial, so `evenLeviEquiv (1, planeResidual D t)` is
  `splitPartExp (t • planeSplit D)` (`evenLeviEquiv_planeResidual`). By
  `planeResidual_apply` it is the diagonal element with entry
  `exp (t · D.weight (middlePos .sp c.widen (resCoord c i)))` at the residual coordinate `i`,
  that is $\mathrm{diag}(e^t, e^{-t})$ with $e^t$ at the coordinate of `D.a`.
* `even_plane_action`: for nonzero `π` with a Hilbert block model as above (and
  `split = true`), `planeResidual D t` acts on the residual representation `σ` by
  `exp (t · ξ (planeSplit D))`. This is the central character of `σ` on the split part of
  the residual $\mathrm{SO}_2$, the extra split direction.

In the notation of the paper, the action of `π` is the action of the zero Levi part twisted by
$|\det g_k|^{\lambda_k}$ on the block `k` with
$\lambda_k = \xi(\texttt{evenBlockSplit}\,e_k)/(d\cdot\mathrm{width}\,k)$ and, in the plane
case, by $|h_{ii}|^{\lambda_0}$ with $\lambda_0 = \xi(\texttt{planeSplit}\,D)/d$.
