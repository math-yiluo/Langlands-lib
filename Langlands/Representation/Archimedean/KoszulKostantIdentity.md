# Kostant's identity for harmonic forms on an abelian nilradical

Let `A ⊆ Fin n` be a block, `𝔩 = 𝔤𝔩_A × 𝔤𝔩_{Aᶜ}` the block subalgebra, and `𝔲` the abelian
subalgebra spanned by the `E_{ab}` with `a ∈ A`, `b ∉ A`. For a family `e` with the `𝔤𝔩_n`
relations whose full Casimir acts by a scalar `c`, let `g` be an alternating value table
supported on `A × Aᶜ`. If its Koszul differential on `𝔲` and its algebraic contraction with
the `e_{ba}` both vanish, then `kostantOp A (formOp e) g = c g`
(`IsGLFamily.kostantOp_formOp_eq`). In `KoszulHarmonicCore` this identity confines the values
of such forms to a sum of block isotypic components.

The identity is derived here by direct computation with the operators of
`KoszulSlotOperators`. In the proof of Kostant's theorem on `𝔲`-cohomology in Knapp–Vogan,
*Cohomological Induction and Unitary Representations* (1995, Theorem 4.139, printed
pp. 307–308), the step showing that no other weights occur uses the center of the universal
enveloping algebra (carried out in §10 there); for harmonic forms on an abelian `𝔲` this
identity takes its place. All declarations are in namespace
`Langlands.Archimedean`. Notation: `Δ_{ij} = formOp e i j` and `θ_{ij} = tupleOp i j` act on
functions `g` of `r` index pairs; `i ∼ j` means `SameBlock A i j`.

## The operators

- `crossTrace A e = ∑_{a ∈ A, b ∉ A} (e_{aa} - e_{bb})`.
- `crossCasimir A e = ∑_{a ∈ A, b ∉ A} e_{ba} e_{ab}`.
- `kostantOp A e = blockCasimir A e + crossTrace A e`: the Casimir element
  `Ω_A = ∑_{i ∼ j} e_{ij} e_{ji}` of `𝔩` plus the cross trace.
- `blockCasimir_apply`, `crossTrace_apply`, `crossCasimir_apply`, `endo_ite_apply`: the
  operators applied to a vector.
- `IsGLFamily.blockCasimir_univ_eq` (**splitting of the Casimir element**):
  `∑_{i,j} e_{ij} e_{ji} = kostantOp A e + 2 crossCasimir A e`, from
  `e_{ab} e_{ba} = e_{ba} e_{ab} + e_{aa} - e_{bb}`.
- `IsGLFamily.commute_crossTrace`, `IsGLFamily.commute_kostantOp`: both commute with every
  `e_{kl}`, `k ∼ l`.
- `IsGLFamily.kostantOp_apply_of_mem_wt`: on `v` of weight `μ`,
  `kostantOp A e v = blockValue A μ · v + 2 ∑_{i ∼ j, i < j} e_{ji} e_{ij} v`
  (from `IsGLFamily.blockCasimir_apply_of_mem_wt`; the cross trace contributes the terms
  `μ_a - μ_b`, `a ∈ A`, `b ∉ A`, of `blockValue A μ`).
- `IsBlockSupported.zero`; `IsBlockSupported.kostantOp`: `kostantOp A Δ` preserves
  block-supported functions.

## The block Casimir on the arguments

- `slotOp_sum`; `slotOp_slotOp_diag` and `slotOp_slotOp_cross`: `slotOp i j ∘ slotOp j i` on one
  argument and on two arguments.
- `filter_sameBlock_of_mem`, `filter_sameBlock_of_not_mem`: the block of an index.
- `sum_sameBlock_slotOp_diag`: on one argument `(a, b)`, `a ∈ A`, `b ∉ A`, the block Casimir
  acts by `#A + #Aᶜ = n`.
- `sum_sameBlock_slotOp_cross`: on two arguments `(a, b)`, `(a', b')` in different positions,
  it gives `Φ(a, b')(a', b) + Φ(a', b)(a, b')`: the two exchanges of first or second indices.
- `IsAltForm.update_update_swap`: exchanging the entries in two positions changes the sign of an
  alternating function.

## The two-body terms

- `tupleOp_tupleOp_apply`, `sum_sum_ite_sum`, `sum_sum_ite_cross`: expansions of double sums.
- `sum_cross_tupleWeight`: for a tuple `y` of `r` pairs in `A × Aᶜ`,
  `∑_{a ∈ A, b ∉ A} (⟨y⟩_b - ⟨y⟩_a) = -r n`.
- `kostantOp_tupleOp_apply_eq_zero` (**the two-body terms cancel**): for alternating `g` and
  `y` as above, `(kostantOp A θ g) y = 0`. The block Casimir of `θ` acts by `n` on each of the
  `r` arguments, its terms on two different arguments cancel by alternation (the two exchanges
  of `sum_sameBlock_slotOp_cross` differ by swapping the two entries), and the cross trace of
  `θ` acts by `-r n` (`tupleOp_self_apply`, `sum_cross_tupleWeight`).

## The cross Casimir identity

The two equations used by the identity are the following.

- `hd` is the equation `e_{ab} (g y) = ∑_k e_{y_k} (g (update y k (a, b)))` for `(a, b)` and
  all entries of `y` in `A × Aᶜ`. For an alternating `f` with value table `g`, this says that
  `∂f` vanishes at `(E_{ab}, E_{y_0}, …, E_{y_{r-1}})`. Moving `E_{ab}` through the arguments
  puts each term in update form. The Lie algebra `𝔲` is abelian, so `∂` has no bracket terms.
- `hd'` is the vanishing of `∑_{a ∈ A, b ∉ A} e_{ba} (g (update y k (a, b)))` for every
  tuple `y` and slot `k`.

For `r > 0`, if `IsUnitaryFamily e` holds (`e_{ab}^* = e_{ba}`), equip the forms on `𝔲`
with the inner products `formInner`, summing over ordered tuples in the orthonormal
matrix-unit basis of `𝔲`. The contraction of an alternating form in the first slot is
`1/r` times the adjoint of `∂` from degree `r - 1` to `r` with these inner products.
In the adjoint pairing, moving the inserted entry to the first slot cancels the differential
sign and gives `r` copies of the same contraction pairing.

Results:

- `cross_ite_left`, `cross_ite_right`, `sum_sum_sum_comm`: reindexing lemmas.
- `IsGLFamily.sum_cross_commutator`: for `β = (c, d)`, `c ∈ A`, `d ∉ A`,
  `∑_{a ∈ A, b ∉ A} [e_{ba}, e_{cd}] x(a, b) = ∑_{i ∼ j} e_{ij} (slotOp j i x β)`.
- `IsGLFamily.crossCasimir_apply_eq` (**the cross Casimir on harmonic forms**): under `hd` and
  `hd'`, `crossCasimir A e (g y) = ∑_{i ∼ j} e_{ij} (θ_{ji} g y)`. Apply `hd` to `e_{ab} (g y)`,
  commute `e_{ba}` past `e_{y_k}`; the terms `e_{y_k} e_{ba}` vanish by `hd'`, and the
  commutators give the right side by `IsGLFamily.sum_cross_commutator`.

## Kostant's identity

- `formOp_apply'`, `formOp_formOp_apply`: `Δ_{ij} = e_{ij} + θ_{ij}` and the expansion of
  `Δ_{ij} Δ_{kl}`. `ite_add_zero'`, `ite_sub_zero'`.
- `IsGLFamily.kostantOp_formOp_eq` (**Kostant's identity**): if `∑_{i,j} e_{ij} e_{ji} = c`,
  and `g` is alternating, supported on tuples of pairs in `A × Aᶜ`, and satisfies `hd` and
  `hd'`, then `kostantOp A Δ g = c g`.

  Proof: at a tuple `y` not in `A × Aᶜ` both sides vanish. Otherwise expand
  `kostantOp A Δ = kostantOp A e + 2 ∑_{i ∼ j} e_{ij} θ_{ji} + kostantOp A θ` (`e` and `θ`
  commute, and the mixed terms of `Ω_A` pair up). Here `kostantOp A θ` vanishes by
  `kostantOp_tupleOp_apply_eq_zero`, `kostantOp A e = c - 2 crossCasimir A e` by
  `IsGLFamily.blockCasimir_univ_eq`, and `crossCasimir A e` cancels the middle term by
  `IsGLFamily.crossCasimir_apply_eq`.
