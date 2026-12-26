# The split part of archimedean classical Levi subgroups in block coordinates

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504, source `agikms-2410-13504-v3-pdf`), write a
standard Levi subgroup of a classical group as
$$M = \mathrm{GL}_{n_1}(E)\times\cdots\times\mathrm{GL}_{n_m}(E)\times G_0$$
and (§1.3) define $H_M \colon M \to \mathfrak a_M = \mathrm{Hom}(\mathrm{Rat}(M), \mathbb R)$ by
$|\chi(m)|_F = e^{\langle H_M(m), \chi\rangle}$ and the twists
$\pi_\lambda(m) = e^{\langle H_M(m), \lambda\rangle}\pi(m)$ for
$\lambda \in \mathfrak a_{M,\mathbb C}^*$. For the Levi subgroup above, $\mathrm{Rat}(M)$ is
spanned by the determinants of the blocks, so $H_M$ records the numbers $\log|\det g_i|$ and
the zero Levi subgroup ${}^0M$ is the common kernel of the characters $|\det g_i|$. This module makes these identifications explicit for the
archimedean realizations of $\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$ over $K=\mathbb R$ or
$K=\mathbb C$, for the flag pair `bcStandard b n K hp c` of a cut `c : EvenOrthogonal.Cuts n`
and the block decomposition `bcLeviEquiv b n K hp c` of
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors`. Here $|\cdot|$ is the
normalized absolute value `localAbs` ($|a| = \|a\|^{[K:\mathbb R]}$).

The unitary groups, the even orthogonal groups and the full orthogonal groups are not treated
in this module.

## Odd diagonal elements of a flag pair

For a `FormLie` structure `F` on a classical group realized in `Matrix (Fin N) (Fin N) K` and a
labelling `lab` of the coordinates with `lab (F.p i) = -lab i`:

* `labelDiagonal K lab φ` is the real diagonal matrix with entry `φ (lab i)` at `i`.
* `labelDiagonal_mem_splitPart`: if `φ : ℤ → ℝ` is odd, `labelDiagonal K lab φ` lies in the
  split part of the flag pair `F.flag lab hl`. The proof takes the grading
  `F.grading (φ ∘ lab)` and uses `Grading.mem_split_iff`: the matrix is the grading element and
  commutes with every block diagonal matrix of the labels.
* `labelSplit F lab hl φ hφ` is this element of the split part.
* `toUnits_splitPartExp_labelSplit`: its exponential in the group is the diagonal matrix with
  entries `exp (φ (lab i))` (via `Matrix.exp_diagonal`).

## Scalar block actions in a Hilbert block model

* `LeviFactor.optionEquiv_mulSingle`: the element `h` in the factor `some k` of the
  `Option`-indexed family corresponds to `(Pi.mulSingle k h, 1)`.
* `IsHilbertBlockModel.block_action_eq_smul`: in a Hilbert block model `π ≅ ⊠_k τ k ⊠ σ` of a
  nonzero representation (`IsHilbertBlockModel A H e π τ σ`), if `e (Pi.mulSingle k h, 1)` acts
  on `π` by a scalar `c`, then `h` acts on `τ k` by `c`. This is
  `TensorRealization.factor_action_eq_smul` for the factor `some k`.

## Symplectic and odd orthogonal groups

Let `b : SplitBC.Family`, `n : ℕ`, `K` an `RCLike` field with the positivity hypothesis `hp`
of `bcGroup`, and `c : EvenOrthogonal.Cuts n`, with blocks `k : c.ends` of widths `c.width k`
and labels `SplitBC.LeviBlocks.key c k < 0`; the coordinates of the block `k` carry the label
`key c k`, those of its dual block `-key c k` and the residual coordinates `0`
(`SplitBC.cutLabel`).

* `blockLabel c x`: for `x : c.ends → ℝ`, the odd function of the labels with
  `blockLabel c x (key c k) = x k` (`blockLabel_key`), `blockLabel c x 0 = 0`
  (`blockLabel_zero`), linear in `x` (`blockLabel_add`, `blockLabel_smul`) and odd
  (`blockLabel_neg`).
* `blockSplit b n K hp c : (c.ends → ℝ) →ₗ[ℝ] (bcStandard b n K hp c).pair.splitPart`, the
  linear map `x ↦ labelSplit (bcLie b n K hp) (cutLabel b c) _ (blockLabel c x) _`, that is the
  diagonal matrix with `x k` on the block `k`, `-x k` on the dual block and `0` on the residual
  coordinates (`coe_blockSplit`).
* `split_eq_blockSplit`: every element `X` of the split part equals `blockSplit x` with `x k`
  the real part of the first diagonal entry of `X` in the block `k`. So `blockSplit` maps
  `ℝ^{c.ends}` onto the split part $\mathfrak a_M$. The proof combines
  three facts on `X`: it is diagonal and constant on each label (`bc_scalar`); its diagonal is
  odd under `i ↦ i.rev` (`split_diag_rev`, from the Lie algebra equation `FormLie.mem` of
  `bcLie` at `(i, i)`), so it vanishes on the residual coordinates; and its diagonal entries
  are real (`split_diag_re`, from `R.dagger X = X` and `R.dagger = star`). Each coordinate is
  then one of `SplitBC.LeviBlocks.cellPos c u` for a block, residual or dual-block cell `u`
  (`cellPos_surjective`). `width_pos` records `0 < c.width k`.
* `posScalar w K t : GL_w(K)`, the scalar matrix `exp t` (`coe_posScalar`), with
  `posScalar_add`, `posScalar_zero`, `posScalar_inv`.
* `bcLeviEquiv_posScalar`: `bcLeviEquiv b n K hp c (k ↦ posScalar (c.width k) K (x k), 1)` is
  the exponential `splitPartExp (blockSplit b n K hp c x)`. So the split component
  $A_M = \exp \mathfrak a_M$ is the group of positive scalars in the blocks. The proof compares
  the entries of `SplitBC.LeviBlocks.leviHom` in the cell coordinates (`leviHom_apply`,
  `coordMatrix`) with the diagonal of `toUnits_splitPartExp_labelSplit`.
* `splitCoord_bcLeviEquiv`: the split coordinate of `bcLeviEquiv b n K hp c (g, h)` is
  `blockSplit b n K hp c (k ↦ log |det g_k| / ([K : ℝ] · c.width k))`. The proof uses
  `split_eq_blockSplit` and computes the first diagonal entry of the block `k` with
  `FlagPair.SplitBlock.splitCoord_apply` for the label block `FlagPair.labelBlock`: its indices
  are the positions `blockPos b c k i` (`exists_blockPos_of_cutLabel`, `blockPos_injective'`),
  so it has `c.width k` elements and its determinant is `det g_k` (`leviHom_blockPos`,
  `Matrix.det_submatrix_equiv_self`).
* `bcLeviEquiv_mem_zeroLevi_iff`: `bcLeviEquiv b n K hp c (g, h)` lies in the zero Levi
  subgroup if and only if `|det g_k| = 1` for every `k`. An element of the Levi subgroup lies
  in the zero Levi subgroup if and only if its split coordinate is `0`
  (`ParabolicPair.splitCoord_of_mem`, `ParabolicPair.mul_splitPartExp_inv_mem`); the split
  coordinate is computed by `splitCoord_bcLeviEquiv`, and `|det g_k| > 0` (`localAbs_pos`).
* `apply_blockSplit`: for a complex linear form `ξ` on the split part,
  `ξ (blockSplit x) = ∑_k x k · ξ (blockSplit (Pi.single k 1))`.
* `bc_block_action`: let `π` be a nonzero Hilbert representation of the Levi subgroup with a
  Hilbert block model `IsHilbertBlockModel _ _ (bcLeviEquiv b n K hp c) π τ σ`, and let the
  split part act on `π` by `exp ξ` (`SmoothModel.Component.SplitAction π ξ`). Then the scalar
  `posScalar (c.width k) K t` acts on `τ k` by `exp (t · ξ (blockSplit (Pi.single k 1)))`.
  This is the central character of the block representation on the positive scalars. For
  irreducible unitary `π`, `SmoothModel.Component.exists_splitAction` gives such a `ξ` with
  imaginary values; `ArchimedeanLeviFactors` gives the block model.
* `bc_action_eq`: under `SplitAction π ξ`, the action of `bcLeviEquiv b n K hp c (g, h)` on
  `π` is
  `exp (∑_k (log |det g_k| / ([K : ℝ] · c.width k)) · ξ (blockSplit (Pi.single k 1)))` times
  the action of its zero Levi part `zeroLeviPart` on the restriction
  `SmoothModel.Component.onZero π`. This is `SplitAction.action` with
  `splitCoord_bcLeviEquiv` and `apply_blockSplit`. In the notation of the paper, the action of
  `π` is the action of the zero Levi part with the block `k` twisted by $|\det g_k|^{\lambda_k}$ with
  $\lambda_k = \xi(\texttt{blockSplit}\,e_k)/([K:\mathbb R]\cdot\mathrm{width}\,k)$.
