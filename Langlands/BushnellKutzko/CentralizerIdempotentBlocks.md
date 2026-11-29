# Block subgroups of `J` and `H` for idempotents of `𝔅`

Let `[𝔄, n, 0, β]` be a simple stratum, `B = End_{F[β]}(V)`, `𝔅 = 𝔄 ∩ B` (the Library's
`centralizerLattice S.chain S.b 0`) and `ε` a complete family of orthogonal idempotents lying in
`𝔅`, with block upper unipotent, block Levi and block lower unipotent subgroups `U`, `M`, `U⁻`
(module `Langlands.BushnellKutzko.IdempotentBlockFactorization`). The module
`Langlands.BushnellKutzko.CentralizerIdempotentBlocks` proves Iwahori factorizations of the
groups `J^k = J^k(β, 𝔄)` and `H^k = H^k(β, 𝔄)` (`simpleJGroup`, `simpleHGroup`), the triviality
of a simple character on `H¹ ∩ U` and `H¹ ∩ U⁻`, and contraction properties of block diagonal
units on `J^k ∩ U`, `J^k ∩ M` and `J^k ∩ U⁻`. Here `𝔍 = 𝔍(β, 𝔄)`, `ℌ = ℌ(β, 𝔄)` are the
Library's `simpleJLattice`, `simpleHLattice`, with layers `𝔍^k`, `ℌ^k` (`simpleJLayer`,
`simpleHLayer`).

## Results

### Factorization

- `exists_upper_levi_lower_of_ideal`, `exists_lower_levi_upper_of_ideal`: for a lattice chain,
  a subgroup `P` with `g ∈ P ↔ g - 1 ∈ I`, where `I ≤ End^k` (`k ≥ 1`) is a two-sided ideal of
  an `𝔬_F`-lattice `Q` containing every `ε i`, every `g ∈ P` factors as `u m l` (respectively
  `l m u`) with `u ∈ P ∩ U`, `m ∈ P ∩ M`, `l ∈ P ∩ U⁻`.
- `simpleJLayer_ideal S hr hs q k`, `simpleHLayer_ideal S hr hs q k`: `𝔍^k ≤ 𝔍` is a two-sided
  ideal of `𝔍`, `ℌ^k ≤ ℌ` is a two-sided ideal of `ℌ`, and `𝔅 ≤ ℌ ≤ 𝔍`.
- `simpleJGroup_mem_iff_layer S hr hs q k g`: for every `k ≥ 0`, `g ∈ J^k` if and only if `g - 1`
  and `g⁻¹ - 1` lie in `𝔍^k`.
- `simpleJGroup_exists_upper_levi_lower`, `simpleJGroup_exists_lower_levi_upper`,
  `simpleHGroup_exists_upper_levi_lower`, `simpleHGroup_exists_lower_levi_upper`: for `k ≥ 1`,
  `J^k = (J^k ∩ U)(J^k ∩ M)(J^k ∩ U⁻) = (J^k ∩ U⁻)(J^k ∩ M)(J^k ∩ U)`, and the same for `H^k`.

### Simple characters

Let `ψ_F` be an additive character as in BK93 (`IsBKAdditiveCharacter`) and
`θ ∈ C(𝔄, 0, β)` (`simpleCharacters ψF S.chain S.n S.b q.tail 0`), a character of `H¹`.

- `simpleCharacter_zero_conj_of_commute`: for a unit `z` commuting with `β` and `h ∈ H¹` with
  `z h z⁻¹ ∈ H¹`, `θ(z h z⁻¹) = θ(h)`.
- `simpleCharacter_eq_one_of_mem_upperUnipotent`, `simpleCharacter_eq_one_of_mem_lowerUnipotent`:
  `θ` is trivial on `H¹ ∩ U` and on `H¹ ∩ U⁻`.

### Contraction

Let `t` be a unit lying in `𝔅`, commuting with every `ε i` and lying in
`relativeOrderNormalizer S.chain S.b` (units commuting with `β` that normalize the lattice
chain), and let `d = diagonalUnit hε ht a = ∑ i, ε i t^{a i}`.

- `simpleJGroup_contraction_hyps S hr hs q hεB htN htB k`: `J^k` and `I = 𝔍^k` satisfy the
  hypotheses of the contraction lemmas of `IdempotentBlockFactorization`: membership by
  `g - 1, g⁻¹ - 1 ∈ 𝔍^k`, stability of `𝔍^k` under `x ↦ ε i x ε j`, under left multiplication
  by `t` and under conjugation by the powers of `t`.
- `simpleJGroup_diagonalUnit_conj_mem_upper` (for antitone `a`): `d (J^k ∩ U) d⁻¹ ⊆ J^k ∩ U`;
  `simpleJGroup_diagonalUnit_conj_mem_levi`: `d (J^k ∩ M) d⁻¹ ⊆ J^k ∩ M`;
  `simpleJGroup_diagonalUnit_inv_conj_mem_lower` (for antitone `a`):
  `d⁻¹ (J^k ∩ U⁻) d ⊆ J^k ∩ U⁻`. These hold for every `k ≥ 0`, in particular for `J = J^0`.

## Proof

`exists_upper_levi_lower_of_ideal` applies `exists_upper_levi_lower` of
`IdempotentBlockFactorization` to `I`: products of elements of `I` lie in `I` because `I ≤ Q`
is an ideal of `Q`, and `1 + x` is a unit for `x ∈ End^k`, `k ≥ 1`
(`LatticeChain.exists_mem_unitFiltration`). The lower–Levi–upper version is the corresponding
theorem `exists_lower_levi_upper`.

`simpleJLayer_ideal`, `simpleHLayer_ideal` and `simpleJGroup_mem_iff_layer` read off the
lattice and group properties of the Library theorems `simpleStratumLatticeProperties` and
`simpleStratumGroupProperties` (modules `SimpleStratumLatticePropertiesProof`,
`SimpleStratumGroupPropertiesProof`); for `k ≥ 1` the membership criterion is
`simpleJGroup_mem_iff_of_pos`, and for `k = 0` it follows from the description of `J` as the
set of `g ∈ U(𝔄)` with `g ∈ 𝔍`. The four
factorizations then follow from `exists_upper_levi_lower_of_ideal` with `Q = 𝔍` (respectively
`Q = ℌ`), which contains the `ε i` because `𝔅 ≤ ℌ ≤ 𝔍`.

`simpleCharacter_zero_conj_of_commute`: the Library theorem `simpleCharacterCovariance`
(module `SimpleCharacterIntertwiningProof`) at indices `(0, 0)`, applied to `z ∈ B^×`, gives
`θ(z h z⁻¹) = θ(h) ψ_{z⁻¹ β z - β}(h)` whenever `h` and `z h z⁻¹` both lie in `H¹`; here
`ψ_c(h) = ψ_F(tr_F(c (h - 1)))` is the element character of `c`. Since `z` commutes with `β`,
`z⁻¹ β z - β = 0`, and the multiplier is `ψ_F(0) = 1`.

`simpleCharacter_eq_one_of_mem_upperUnipotent`: by the Library theorem
`simpleCharacter_trivial_on_deep_units`, there is `N ≥ 1` with `U^N(𝔄) ≤ H¹` and `θ` trivial on
`U^N(𝔄)`. Let
`ϖ` be a uniformizer of `F` and `d = ∑ i, ε i ϖ^{N (R - i)}`; this unit commutes with `β`
because the `ε i ∈ 𝔅` do. For `h ∈ H¹ ∩ U`, the block `(i, j)` of `d (h - 1) d⁻¹` is zero for
`j ≤ i` and equals `ϖ^{N (j - i)} ε i (h - 1) ε j` for `j > i`, which lies in
`𝔓^{1 + N (j - i) e} ⊆ 𝔓^N`, `e ≥ 1` the period of the chain, so `d h d⁻¹ ∈ U^N(𝔄)` (`SplitBlocks.mem_unitFiltration_of_sub_one_mem`).
In particular `d h d⁻¹ ∈ H¹`, so `θ` can be evaluated on this conjugate, and
`θ(h) = θ(d h d⁻¹) = 1` by `simpleCharacter_zero_conj_of_commute`. The lower unipotent case
is the upper unipotent case for the reversed family.

`simpleJGroup_contraction_hyps`: the ideal properties of `𝔍^k` give stability under
multiplication by `ε i, t ∈ 𝔅 ≤ 𝔍`; conjugation by `t^m ∈ relativeOrderNormalizer S.chain S.b`
preserves `𝔍^k` by the conjugation clause of `simpleStratumLatticeProperties`. The three
contraction statements are then `diagonalUnit_conj_mem_upper`, `diagonalUnit_conj_mem_levi` and
`diagonalUnit_inv_conj_mem_lower` of `IdempotentBlockFactorization`.

## Relation to the literature

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, (7.1.14) and (7.1.19), printed pp. 213–214
(PDF page = printed page + 12), prove the Iwahori decompositions of `H`, `H¹`, `J`, `J¹` and the
triviality of `θ` on `H¹ ∩ U^±` for the parabolic of an `E`-decomposition of `V` subordinate to
`𝔅`. The statements here hold for every complete family of orthogonal idempotents of `𝔅`, with
no subordination condition. The factorization uses the ideal structure of `𝔍^k` and `ℌ^k` in
place of the explicit block description (7.1.15). The triviality of `θ` is proved by
conjugating into deep unit groups by an element of `F[β]`-centralizing block diagonal form,
instead of the induction along `β` in the proof of (7.1.19). That every `z ∈ B^×` intertwines
`θ`, that is `θ(z h z⁻¹) = θ(h)` whenever both sides are defined, is contained in BK93 (3.3.2),
printed p. 105, which computes `I_G(θ) = J¹ B^× J¹` for `θ ∈ C(𝔄, 0, β)`.
