# The split part of archimedean unitary Levi subgroups in block coordinates

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), write a
standard Levi subgroup of a classical group as
$$M = \mathrm{GL}_{n_1}(E)\times\cdots\times\mathrm{GL}_{n_m}(E)\times G_0$$
and (§1.3) define $H_M \colon M \to \mathfrak a_M = \mathrm{Hom}(\mathrm{Rat}(M), \mathbb R)$ by
$|\chi(m)|_F = e^{\langle H_M(m), \chi\rangle}$ and the twists
$\pi_\lambda(m) = e^{\langle H_M(m), \lambda\rangle}\pi(m)$ for
$\lambda \in \mathfrak a_{M,\mathbb C}^*$. For a unitary group over $F = \mathbb R$ split by
$E = \mathbb C$, the blocks are $\mathrm{GL}_{n_i}(\mathbb C)$, the real rational characters
of $M$ are spanned by the norms $N_{\mathbb C/\mathbb R}(\det g_i)$, and the residual unitary
group $G_0$ has no nontrivial real rational character. Since
$|N_{\mathbb C/\mathbb R}(z)|_{\mathbb R} = |z|_{\mathbb C}$, the map $H_M$ records the numbers
$\log|\det g_i|_{\mathbb C}$ and the zero Levi subgroup ${}^0M$ is the common kernel of the
characters $|\det g_i|_{\mathbb C}$.

This module makes these identifications explicit for the archimedean realization
`unitaryReal (size b n)` of the quasi-split real unitary group
(`QuasiSplitUnitary.groupOf Complex.conjAe`), for the flag pair `unitaryStandard b c` of a cut
`c : EvenOrthogonal.Cuts n` and the block decomposition
$$\texttt{unitaryLeviEquiv}\ b\ c :
  \textstyle\prod_k \mathrm{GL}_{\mathrm{width}\,k}(\mathbb C) \times
  U_{\mathrm{size}\,b\,(n - c.\mathrm{last})} \cong M$$
of `Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors`. In matrix coordinates
`unitaryLeviEquiv b c (g, h)` is `QuasiSplitUnitary.Levi.insertBlocks`: the block `g_k` on the
positions `blockPos b c k`, the residual matrix `h` on the middle positions, and on the dual
block the conjugate inverse transpose of `g_k` with the signs of the signed antidiagonal form
(`QuasiSplitUnitary.Levi.insertBlocks_left`, `insertBlocks_middle`, `insertBlocks_right`).
Here $|\cdot|_{\mathbb C}$ is the normalized absolute value `localAbs`,
$|z|_{\mathbb C} = |z|^2$, and $[\mathbb C : \mathbb R] = 2$ (`Complex.finrank_real_complex`).

The module reuses the label functions `blockLabel`, the split elements `labelSplit`, the
positive scalars `posScalar` and `IsHilbertBlockModel.block_action_eq_smul` of
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSplit`, and the criterion
`mem_zeroLevi_iff_splitCoord_eq_zero` of
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit`.

## The split part

Let `b : SplitBC.Family`, `n : ℕ` and `c : EvenOrthogonal.Cuts n`, with blocks `k : c.ends` of
widths `c.width k` and labels `SplitBC.LeviBlocks.key c k < 0`; the coordinates of the block
`k` carry the label `key c k`, those of its dual block `-key c k` and the residual coordinates
`0` (`SplitBC.cutLabel`).

* `unitaryBlockSplit b c : (c.ends → ℝ) →ₗ[ℝ] (unitaryStandard b c).pair.splitPart`, the linear
  map `x ↦ labelSplit (unitaryLie (size b n)) (cutLabel b c) _ (blockLabel c x) _`, that is the
  real diagonal matrix with `x k` on the block `k`, `-x k` on the dual block and `0` on the
  residual coordinates (`coe_unitaryBlockSplit`).
* `unitary_split_diag_re`: the diagonal entries of an element `X` of the split part are real,
  from `R.dagger X = X` and `R.dagger = star` (`FormLie.dagger` of `unitaryLie`).
* `unitary_split_diag_rev`: `X i.rev i.rev = -X i i`. This is the Lie algebra equation
  `FormLie.mem` of `unitaryLie` at `(i, i)`, which reads
  `conj (X i.rev i.rev) · c_i + c_i · X i i = 0` with a unit `c_i`, together with the reality
  of the diagonal.
* `split_eq_unitaryBlockSplit`: every element `X` of the split part equals
  `unitaryBlockSplit b c x` with `x k` the real part of the first diagonal entry of `X` in the
  block `k`. So `unitaryBlockSplit` maps `ℝ^{c.ends}` onto the split part $\mathfrak a_M$. The
  proof uses that `X` is diagonal and constant on each label (`unitary_scalar`), so it is
  constant on each block; by `unitary_split_diag_rev` it is the negative on the dual block and
  vanishes on the residual coordinates, whose labels are fixed by `i ↦ i.rev`. Each coordinate
  is one of `SplitBC.LeviBlocks.cellPos c u` for a block, residual or dual-block cell `u`
  (`cellPos_surjective`).

## Split component, split coordinate and zero Levi subgroup

* `unitaryLeviEquiv_posScalar`:
  `unitaryLeviEquiv b c (k ↦ posScalar (c.width k) ℂ (x k), 1)` is the exponential
  `splitPartExp (unitaryBlockSplit b c x)`. So the split component $A_M = \exp \mathfrak a_M$
  is the group of positive real scalars in the blocks. The proof compares the entries of
  `insertBlocks` with the diagonal of `toUnits_splitPartExp_labelSplit`: entries between
  coordinates of different labels vanish (`insertBlocks_diagonal`); on the block `k` the entry
  is that of the scalar `exp (x k)`; on the residual coordinates that of the identity; on the
  dual block it is the conjugate of the entry of the scalar `exp (-x k)` with the sign
  $(-1)^{a}(-1)^{a} = 1$ on the diagonal.
* `splitCoord_unitaryLeviEquiv`: the split coordinate of `unitaryLeviEquiv b c (g, h)` is
  `unitaryBlockSplit b c (k ↦ log |det g_k|_ℂ / (2 · c.width k))`. The proof uses
  `split_eq_unitaryBlockSplit` and computes the first diagonal entry of the block `k` with
  `FlagPair.SplitBlock.splitCoord_apply` for the label block `FlagPair.labelBlock`: its indices
  are the positions `blockPos b c k i` (`exists_blockPos_of_cutLabel`, `blockPos_injective'`),
  so it has `c.width k` elements, and its determinant is `det g_k` (`insertBlocks_left`,
  `Matrix.det_submatrix_equiv_self`).
* `unitaryLeviEquiv_mem_zeroLevi_iff`: `unitaryLeviEquiv b c (g, h)` lies in the zero Levi
  subgroup if and only if `|det g_k|_ℂ = 1` for every `k`. The residual coordinate `h` is
  unrestricted. The proof combines `mem_zeroLevi_iff_splitCoord_eq_zero`,
  `splitCoord_unitaryLeviEquiv`, the diagonal entry of `unitaryBlockSplit` on the block `k`,
  and `|det g_k|_ℂ > 0` (`localAbs_pos`).

## The split character in block coordinates

* `apply_unitaryBlockSplit`: for a complex linear form `ξ` on the split part,
  `ξ (unitaryBlockSplit x) = ∑_k x k · ξ (unitaryBlockSplit (Pi.single k 1))`.
* `unitary_block_action`: let `π` be a nonzero Hilbert representation of the Levi subgroup
  with a Hilbert block model `IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ`, and let the
  split part act on `π` by `exp ξ` (`SmoothModel.Component.SplitAction π ξ`). Then the scalar
  `posScalar (c.width k) ℂ t` acts on `τ k` by
  `exp (t · ξ (unitaryBlockSplit (Pi.single k 1)))`. This is the central character of the
  block representation on the positive real scalars. For irreducible unitary `π`,
  `SmoothModel.Component.exists_splitAction` gives such a `ξ` with imaginary values, and
  `unitary_exists_isHilbertBlockModel` of `ArchimedeanLeviFactors` gives the block model.
* `unitary_action_eq`: under `SplitAction π ξ`, the action of `unitaryLeviEquiv b c (g, h)` on
  `π` is
  `exp (∑_k (log |det g_k|_ℂ / (2 · c.width k)) · ξ (unitaryBlockSplit (Pi.single k 1)))`
  times the action of its zero Levi part `zeroLeviPart` on the restriction
  `SmoothModel.Component.onZero π`. This is `SplitAction.action` with
  `splitCoord_unitaryLeviEquiv` and `apply_unitaryBlockSplit`. In the notation of the paper,
  the action of `π` is the action of the zero Levi part with the block `k` twisted by
  $|\det g_k|_{\mathbb C}^{\lambda_k}$ with
  $\lambda_k = \xi(\texttt{unitaryBlockSplit}\,e_k)/(2\cdot\mathrm{width}\,k)$.
