# The induced `κ`-intertwiner of a normalized product induction

The module `Langlands.BaseChange.CyclicInductionInducedIntertwiner` defines the operator
that Henniart and Lemaire attach to a normalized product induction of
`κ`-stable representations, and the block shape used to induce from
`GL_{m₁d}(F) × ⋯ × GL_{m_rd}(F)`.

## Definitions

- `scaledBlockShape B d hd`: for a block shape `B = (m₁, …, m_r)` of `m`
  and `d > 0`, the block shape `(m₁d, …, m_rd)` of `md`, in the same order.
  The embedding `restrictionEmbedding b m : GL_m(E) → GL_{md}(F)` of
  `Langlands/BaseChange/CyclicInductionTransfer.lean` reads the index
  `(i, k) ∈ Fin m × Fin d` as `d i + k`, so it sends the standard Levi
  subgroup `GL_{m₁}(E) × ⋯ × GL_{m_r}(E)` of `B` into the standard Levi
  subgroup of `scaledBlockShape B d hd`, and the standard upper parabolic
  subgroup into the standard upper parabolic subgroup.
- `kappaDeterminantCharacter κ n`: `κ ∘ det` on `GL_n(F)` with values in
  `ℂˣ`, for `κ : Fˣ →* Circle`.
- `kappaDeterminantKernel κ hκ n`: its kernel, an open subgroup when `κ` is
  continuous. `isLocallyConstant_circleCharacter` shows that a continuous
  `Circle`-valued character of `Fˣ` is locally constant.
- `leviTensorOperator B A`: the operator `A₁ ⊗ ⋯ ⊗ A_r` on the tensor
  product of the block spaces (`PiTensorProduct.map`).
- `inducedKappaIntertwiner B κ hκ π A hA`: for representations `π_i` of the
  blocks `GL_{n_i}(F)` and operators `A_i` with
  `IsKappaIntertwiner κ (π i) (A i)` (that is, `A_i ≠ 0` and
  `π_i(g) A_i = κ(det g) A_i π_i(g)`), the linear endomorphism of the space
  of `(LocalFieldData.ofInstances F).normalizedProductInduced B π` given by

  ```text
  A(f)(g) = κ(det g) · (A₁ ⊗ ⋯ ⊗ A_r)(f(g)).
  ```

  The proofs `hκ` of continuity of `κ` and `hA` enter only in showing that the
  new function is again a smooth induced function.

## Results

- `Langlands.Classification.CuspidalProductContragredient.determinant_parabolic`: the determinant of an element of the
  standard upper block parabolic subgroup is the product of the determinants
  of its diagonal blocks.
- `blockTensor_leviTensorOperator`: for `κ`-intertwiners `A_i`,
  `(π₁ ⊗ ⋯ ⊗ π_r)(l) ∘ (A₁ ⊗ ⋯ ⊗ A_r) = (∏ κ(det l_i)) (A₁ ⊗ ⋯ ⊗ A_r) ∘ (π₁ ⊗ ⋯ ⊗ π_r)(l)`.
- The function `g ↦ κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` again satisfies the
  covariance `f(p g) = δ_P(p)^{1/2} (π₁ ⊗ ⋯ ⊗ π_r)(p) f(g)`: the factor
  `κ(det p)` produced by `κ(det(p g))` is the factor `∏ κ(det p_i)` produced
  by moving `A₁ ⊗ ⋯ ⊗ A_r` past the Levi action, where the `p_i` are the
  diagonal blocks of `p`. It is right invariant under the intersection of an
  open subgroup fixing `f` with `kappaDeterminantKernel κ hκ n`.
- `eval_inducedKappaIntertwiner`: the defining formula.
- `inducedKappaIntertwiner_comp`: the relation
  `i(π)(g) ∘ A = κ(det g) · (A ∘ i(π)(g))` of `IsKappaIntertwiner`, since
  the group acts by right translation and `κ(det(x g)) = κ(det x) κ(det g)`.
  The module does not prove that `A` is nonzero.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction
  automorphe*, J. reine angew. Math. 645 (2010), 41–84.
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`,
  SHA-256 `3606008fe60d58b356d08fec0d16a412bcc3c2cda25bc50510ddf5321ee5251e`.
  §3.4, printed p. 56, the Levi subgroups and the induced spaces; §3.5,
  printed p. 56, the operator `A(f)(g) = κ(g) A_L(f(g))`. Henniart and
  Lemaire induce from the lower block parabolic subgroup; the formula for
  the operator is the same for the upper one.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local
  non-archimedean fields)*, Duke Math. J. 78 (1995), 131–192.
  `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
  §4.6, Lemma 2 and its proof, printed p. 150: the intertwining operator of
  the induced representation is obtained by inducing that of the Levi
  representation.
