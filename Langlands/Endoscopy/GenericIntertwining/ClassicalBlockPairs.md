# The weight-space pairs of a classical parameter

The frame weight data `frameWeightData A M̂ wt pair cont` of
[ClassicalWeightData](ClassicalWeightData.md) take an arbitrary family `pair` of Weil–Deligne
pairs, one for each dual weight. Arthur's normalizing factor uses the pairs that a parameter
`φ` gives: the `β`-weight space of the dual Lie algebra, with the action of `W_F` through `φ`.
The normalizing factor is that of J. Arthur, *The endoscopic classification of representations:
orthogonal and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, (2.3.2) and
(2.3.3), p. 80. Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, p. 25, write it with the
adjoint representation of `ᴸM°` and the Artin factors `L(s, ρ ∘ φ)`. This module defines the
predicates `BlockPairs` and `UnitaryBlockPairs`, which pin `pair` to the parameter. It proves
that the rank-one factors and the normalizing factors of the frame weight data then depend only
on the parameter.

## The parameter by weight spaces

The parameter is given through the standard representation `V` of the dual group. AGIKMS §1.10,
p. 29, decompose it along the blocks of a standard Levi subgroup
`M ≅ GL_{k_t} × ⋯ × GL_{k_1} × G_0` as `V = V_t ⊕ ⋯ ⊕ V_1 ⊕ V_0 ⊕ V_{-1} ⊕ ⋯ ⊕ V_{-t}`,
with `V_{-i}` carrying the (conjugate-)dual of the parameter on `V_i`. Restricted to the split
centre of `M̂`, the weight of `V_{±i}` is `±e_i` and that of `V_0` is `0`. So the parameter is a
function `X` on the restricted standard weights:

* `standardWeights M̂` is the set of restricted standard weights: `0` together with the
  restrictions `restrict M̂ (± axis i)` of the signed coordinates.
* `X χ : Σ d, LRep nonarchimedean W d` is the `χ`-weight space of `V`, a parameter in matrix
  form of the Weil group `W` (`W_F` for the split and even orthogonal groups,
  `ClassicalReflection.Tower.base F`; `W_E` for the unitary groups, `weilSubgroup F E`).
* `restrictedCoroots M̂` is the set of restrictions to the split centre of `M̂` of the absolute
  coroots `coroots k n`.

`BlockPairs` and `UnitaryBlockPairs` do not ask that `X (-χ)` be the (conjugate-)dual of `X χ`.
A parameter gives such an `X`, and for it the two descriptions of a weight below agree.

## The pairs

The dual Lie algebra lies in `End V = ⊕ V_χ ⊗ V_{χ'}^∨`. Its part of weight `β = χ - χ'` is
derived from this decomposition as follows. Here `χ, χ'` are restricted standard weights and
`β` is a nonzero restricted coroot.

The restricted weights `e_i` of distinct blocks are linearly independent. So `χ` and `-χ'` are
the only two restricted standard weights with sum `β`, up to order.

* **Symplectic and orthogonal groups (`BlockPairs`).** These are `Sp_{2n}`, `SO_{2n+1}` and the
  quasi-split `SO_{2n}` and `O_{2n}`. The dual Lie algebra is `∧² V` when the dual group is
  orthogonal and `Sym² V` when it is symplectic (`G = SO_{2n+1}`, kind `odd`).
  For `χ' ≠ -χ` its `β`-part is `V_χ ⊗ V_{-χ'} ≅ V_χ ⊗ V_{χ'}^∨`, and `pair β` is equivalent to
  the factor pair of `ClassicalReflection.mixedL (X χ).2 (X χ').2`. For `χ' = -χ` it is the
  signed square of `V_χ`, and `pair β` is equivalent to the factor pair of
  `ClassicalReflection.squareL (squareSign k) (X χ).2`. Here `squareSign k` is `1` (symmetric
  square) for kind `odd` and `-1` (exterior square) otherwise.
* **Unitary groups (`UnitaryBlockPairs`).** `E/F` is quadratic, `w ∈ W_F` lies outside `W_E`,
  and `r` is the residual dimension. The pairs are taken over `W_F`. The `β`-part combines the
  block `(χ, χ')` with its image under the Galois action. For `χ' ≠ -χ` it is induced from
  `W_E`: `pair β` is equivalent to `inducedPair F (baseExtension F) E bot_le` of the factor pair
  over `E` of `mixedL (X χ).2 (X χ').2`. For `χ' = -χ` it is the signed Asai representation:
  `pair β` is equivalent to the factor pair of `ClassicalReflection.Tower.asaiL r h w hw (X χ).2`.
  The sign of `asaiL` is the one for residual dimension `r`, and it serves every block. In the
  root Levi subgroup of `2e_i`, the block of `e_i` and the residual group form
  `U_{r + 2k_i}`, and `GL_{k_i} × U_r` is a maximal Levi subgroup of it with residual
  dimension `r`.

"Factor pair" means `Parameter.artinFactorPair`, the dual of the geometric Weil–Deligne pair of
an `LRep` (see [CommonClosurePair](../Parameter/CommonClosurePair.md)). It is the input to the
Artin-convention factors. Equivalence is `WeilDeligneRepresentation.Equiv`.

For a maximal Levi subgroup these are the summands of the Library's graded decompositions
`ClassicalReflection.Tower.IsometryGrades` and `ClassicalReflection.Tower.UnitaryGrades` in
`Langlands.Endoscopy.Classical.ReflectionStatement`. There the first summand is the factor pair
of `mixedL`, induced from `E` in the unitary case. The second is the factor pair of `squareL`
with transpose sign `-q.ε` or of `asaiL`.

For the full orthogonal group `O_{2m+2}`, take the Levi datum `Even.fullLevel`, whose split
centre is the split centre `A_{M°}` of the identity component (AGIKMS §1.7, p. 25, use the
adjoint representation of `ᴸM°`). When `M°` has the split factor `SO_2 ≅ GL_1`, its
coordinate `e_last` lies in this split centre. For a parameter, `X e_last` is then a character
`χ` of `W_F` and `X (-e_last)` is `χ^{-1}`. The weight `e_I + e_last = e_I - (-e_last)` carries
the factor pair of `X e_I ⊗ χ`, and `e_I - e_last` that of `X e_I ⊗ χ^{-1}`.

## The lemmas

* `exists_sub_of_mem_coroots`: every absolute coroot is `a - b` with each of `a, b` either `0`
  or a signed coordinate `± e_i`. The witnesses are `e_i - e_j` for differences,
  `e_i - (-e_j)` for sums, `e_i - (-e_i)` for the long coroots `2e_i` of kind `odd`, `e_i - 0`
  for the short coroots of kind `symplectic`, and `a` and `b` swapped for negative coroots.
* `restrict_mem_standardWeights`: the restriction of `0` or of `± e_i` lies in
  `standardWeights M̂`.
* `exists_standardWeights_of_mem_leviWeights`: every dual weight `β` of `n̂_H ∩ 𝔩̂`
  (`leviWeights A M̂ L H`) is `χ - χ'` with `χ, χ'` restricted standard weights, and
  `χ - χ'` is a nonzero restricted coroot. Write `β` as the restriction of a coroot `r = a - b`
  and take `χ, χ'` to be the restrictions of `a, b` (`restrict M̂` is additive). `PositiveOn`
  gives a split central cocharacter `y` with `⟨r, y⟩ > 0`, and `β y = ⟨r, y⟩`, so `β ≠ 0`.
* `leviFactor_frameWeightData_congr`: if `pair β` and `pair' β` are equivalent for every `β` in
  `leviWeights A M̂ L H`, the two frame weight data have the same `leviFactor` at `(L, H, H')`.
  It is a product of rank-one factors, each invariant under equivalence by
  `rankOneFactor_eq_of_equiv`.
* `BlockPairs.equiv` and `UnitaryBlockPairs.equiv`: two families of pairs pinned by the same `X`
  are equivalent at every nonzero restricted coroot `χ - χ'`, through the common pinned pair.
* `BlockPairs.leviFactor_eq` and `UnitaryBlockPairs.leviFactor_eq`: for two such families the
  functions `leviFactor C (frameWeightData A M̂ wt pair cont) λ` agree. Combine the three
  previous lemmas.
* `BlockPairs.normalizingFactor_eq` and `UnitaryBlockPairs.normalizingFactor_eq`: so do
  Arthur's normalizing factors `normalizingFactor std M C _ λ Q Q'`, which are
  `rootFactorProduct` of `leviFactor`.

The decomposition of the dual Lie algebra into the pieces above is derived here from the
standard representation. It is not stated in Lean. `BlockPairs` and `UnitaryBlockPairs` record
its outcome as a hypothesis on `pair`.
