# Growth of Levi Whittaker functionals on block tensors

Module `Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.TensorGrowth`,
namespace `Langlands.Endoscopy.GenericIntertwining.BlockModels`.

This is a helper module for `BlockJacquetProof.Convergence`, the absolute
convergence of the Jacquet integral on standard block induction used for
`BlockModels.JacquetExistence` (AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.8). It
proves that a Whittaker functional `ω` on the untwisted tensor product
`π_1 ⊗ ⋯ ⊗ π_r` of irreducible tempered blocks satisfies
`|ω(b · w)| ≤ C_w ∏_i ‖b_i‖^D` on the block Levi
`GL_{N_1}(F) × ⋯ × GL_{N_r}(F)`.

## Provenance

The content is internal to the convergence proof. The estimate is the usual
polynomial bound for Whittaker functionals on the Levi that enters the
convergence of Jacquet integrals. The route taken here: Whittaker
multiplicity one for each irreducible block makes `ω` a product of block
functionals on pure tensors. Each block functional then satisfies the uniform
geometric growth `RankinSelberg.TwoBlockConvergence.exists_growth`
(module `TwoBlockJacquetConvergence.FunctionalGrowth`), which is converted
from the bounding exponent of a matrix to its norm.

Throughout, `‖g‖` is the residue-normalized norm
`max(|g_ij|, |(g⁻¹)_ij|)` (`HarishChandraSchwartz.glNorm` for the absolute
value `LocalField.residueNormalizedAbsoluteValue`), `q` is the residue field
cardinality and `ϖ` is the canonical uniformizer
`LocalFactor.PadicAbelian.uniformizerUnit`.

## Norms (section `Norm`)

- `blockNorm F g`: the norm `‖g‖` of `g ∈ GL_d(F)` for `d ≠ 0`;
  `one_le_blockNorm`: `1 ≤ ‖g‖`.
- `residueAbs_uniformizerUnit`: `|ϖ| = q⁻¹`. Both `ϖ` and
  `LocalField.uniformizer` are uniformizing elements, so they have the same
  valuation (`RankinSelberg.UnramifiedPairTorus.valuation_eq_of_isUniformizingElement`).
- `isEntryBounded_of_blockNorm_le`: if `‖g‖ ≤ q^e`, then `g` is bounded by `e`
  (`RankinSelberg.TwoBlockConvergence.IsEntryBounded`).
- `exists_entryBounded_pow_le`: if `1 ≤ B ≤ q^D`, every `g` is bounded by some
  `e` with `B^e ≤ B ‖g‖^D`. Proof: take the least `e` with `‖g‖ ≤ q^e`; for
  `e = e' + 1`, `q^{e'} < ‖g‖`, so `B^e ≤ B (q^D)^{e'} ≤ B ‖g‖^D`.

## One block (section `Block`)

- `exists_block_functional`: for an irreducible admissible representation `ρ`
  of `GL_d(F)`, `d ≠ 0`, there are a functional `ℓ` and an exponent `D` such
  that every Whittaker functional of `ρ` for `entrywiseCharacter ψ.complex d`
  is a multiple of `ℓ`, and every `v` has `|ℓ(ρ(g) v)| ≤ C_v ‖g‖^D`.
  Proof: write `d = n + 1`, so that the character is `standardCharacter ψ n`
  (`entrywiseCharacter_eq_standardCharacter`). If there is no nonzero
  Whittaker functional, take `ℓ = 0`. Otherwise take a nonzero one; the
  multiples statement is
  `Classification.SupercuspidalDerivativesProof.multiplicityOne_of_topologicalData`.
  `ρ` is finitely generated over the group algebra because it is irreducible
  (`Representation.irreducible_iff_isSimpleModule_asModule`). `ψ` is trivial
  on a power of the maximal ideal (`exists_additiveTrivialAt`, argued as in
  `TwoBlockConvergence.exists_functional_growth`). Then `exists_growth` gives
  `|ℓ(ρ(g) v)| ≤ C_v B^e` for `g` bounded by `e`, and
  `exists_entryBounded_pow_le` with `B ≤ q^D` turns this into the norm bound.

## Multilinear forms (section `Multilinear`)

- `exists_multilinear_eq_prod`: if every slot functional
  `y ↦ Φ(x_1, …, y, …, x_r)` of a multilinear form `Φ` is a multiple of
  `ℓ_i`, then `Φ = c ∏_i ℓ_i` for a constant `c`. Proof: if some `ℓ_a = 0`,
  every slot functional at `a` vanishes and `Φ = 0`. Otherwise choose `u_i`
  with `ℓ_i(u_i) = 1`; replacing the arguments of `Φ` by the `u_i` one slot at
  a time (induction over finite sets of slots) gives
  `Φ(x) = (∏_i ℓ_i(x_i)) Φ(u)`.

## Block tensors (section `Tensor`)

- `blockSize_neZero`: block sizes are nonzero (from `BlockShape.positive`).
- `leviTensor_zero_tprod`: `(leviTensor T B π 0)` acts on a pure tensor
  blockwise, from `Unnormalized.inducingAction_tprod` at `s = 0`.
- `mulSingle_mem_leviUpperUnipotent`, `slot_mem_functionals`: if `ω` is a
  Levi Whittaker functional (for `leviWhittakerCharacter B ψ.complex`), each
  slot functional `w ↦ ω(⊗ (x with w in slot i))` is a Whittaker functional of
  `π_i`. Proof: apply the equivariance of `ω` to the Levi element with an
  upper unipotent `n` in block `i` and the identity elsewhere; the character
  takes the value of `entrywiseCharacter` at `n`.
- `exists_tensor_growth`: there is `D` such that every `w` has `C ≥ 0` with
  `|ω((leviTensor T B π 0)(b) w)| ≤ C ∏_i ‖b_i‖^D` for every
  `b ∈ GL_{N_1}(F) × ⋯ × GL_{N_r}(F)`. Proof: `D` is the sum of the block
  exponents. On a pure tensor, `ω` is `c ∏_i ℓ_i` by the two previous items
  and `exists_multilinear_eq_prod`, so the block bounds multiply. Sums of
  pure tensors follow by `PiTensorProduct.induction_on`.
