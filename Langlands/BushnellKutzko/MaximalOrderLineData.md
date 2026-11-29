# Line data from a line decomposition

Let `[𝔄, n, 0, β]` be a simple stratum, `B = End_{F[β]}(V)`, `𝔅 = 𝔄 ∩ B` (the Library's
`centralizerLattice S.chain S.b 0`), and write `J = J(β, 𝔄)`, `J¹ = J¹(β, 𝔄)`,
`H¹ = H¹(β, 𝔄)` (`simpleJ`, `simpleJGroup … 1`, `simpleHGroup … 1`). For a complete family `ε`
of orthogonal idempotents of `𝔅`, let `U`, `M`, `U⁻` be its block upper unipotent, block Levi
and block lower unipotent subgroups (`upperUnipotent hε`, `blockLevi ε`, `lowerUnipotent hε`
of the module `Langlands.BushnellKutzko.IdempotentBlockFactorization`). The module
`Langlands.BushnellKutzko.MaximalOrderLineData` proves that, for a line decomposition `(ε, t)`
(`IsLineDecomposition`, module `MaximalOrderLineIdempotents`), the triple `(U⁻, M, U)` satisfies
all conditions of the structure `LineData` of the module
`Langlands.BushnellKutzko.MaximalOrderBetaExtension.Assembly`. The exceptions are the
coprimality of `[J : (J ∩ U) J¹]` with `p` and the doubling condition, which are hypotheses of
`IsLineDecomposition.lineData`.

## Results

- `mem_relativeUnitFiltration_zero_of_mem L β hg hgi`: a unit `g` with `g, g⁻¹ ∈ 𝔅` lies in
  `U(𝔅) = B^× ∩ U(𝔄)` (`relativeUnitFiltration L β 0`).
- `isIwahoriFactorization_simpleJGroup_one S hr hs q hε hεB`: for any complete family `ε` of
  orthogonal idempotents in `𝔅`, `IsIwahoriFactorization J¹ U⁻ M U` holds (module
  `MaximalOrderBetaExtension.FixedVectors`): `J¹ = (J¹ ∩ U⁻)(J¹ ∩ M)(J¹ ∩ U)` and `M`
  normalizes `U` and `U⁻`.
- `diagonalUnit_mem_centralizerUnitGroup S hε ht hεβ htβ a`: if `t` and the `ε i` commute with
  `β`, then `d = ∑ i, ε i t^{a i}` (`diagonalUnit hε ht a`) lies in `B^×`.

For a line decomposition `hL : IsLineDecomposition S hε t` (namespace `IsLineDecomposition`):

- `commute_b`, `commute_b_t`: `β` commutes with every `ε i` and with `t`.
- `exists_longest hL q`: there is `w₀ ∈ J` with `w₀ U w₀⁻¹ ⊆ U⁻` and `w₀⁻¹ U⁻ w₀ ⊆ U`.
- `exists_cartan_contracting hL hr hs q hy`: every `y ∈ B^×` is `k₁ d k₂` with `k₁, k₂ ∈ J`,
  `d = ∑ i, ε i t^{a i} ∈ B^×` for an antitone `a`, and `d` contracting the factorization of
  `J¹` (`IsContracting J¹ U⁻ M U d`, module `MaximalOrderBetaExtension.ContractingIntertwining`):
  `d (J¹ ∩ U) d⁻¹ ⊆ J¹ ∩ U`, `d (J¹ ∩ M) d⁻¹ ⊆ J¹ ∩ M` and `d⁻¹ (J¹ ∩ U⁻) d ⊆ J¹ ∩ U⁻`.
- `diagonalUnit_conj_mem_simpleJ_upper hL hr hs q ha hg`: for `a` antitone,
  `d (U(𝔅) ∩ U) d⁻¹ ⊆ J ∩ U`.
- `diagonalUnit_mul_eq_of_mem_levi hL a hg`: every `g ∈ U(𝔅) ∩ M` commutes with `d`.
- `exists_pow_mem_simpleJGroup_one_of_mem_levi hL q`: there is `e` prime to the residue
  characteristic `p` of `F` with `g^e ∈ J¹` for every `g ∈ U(𝔅) ∩ M`.
- `intertwiningDomain_le_closure_contractingGenerators_diagonalUnit hL hr hs q ha`: for `a`
  antitone, `J ∩ d⁻¹ J d` (`intertwiningDomain J J d`) is contained in the subgroup generated
  by `contractingGenerators J¹ J U⁻ M U d p`. This generating set consists of the `g ∈ J¹` with
  `d g d⁻¹ ∈ J¹`, the `g ∈ J ∩ U` with `d g d⁻¹ ∈ J ∩ U`, the `g ∈ J ∩ U⁻` with
  `d g d⁻¹ ∈ J ∩ U⁻`, and the `g ∈ J ∩ M` commuting with `d` that have a power `g^e ∈ J¹` with
  `e` prime to `p`.
- `lineData hL hr hs q hψ hθ hcop hdbl`: let `ψ_F` be an additive character as in BK93
  (`IsBKAdditiveCharacter`) and `θ ∈ C(𝔄, 0, β)`. Suppose that `[J : (J ∩ U) J¹]` is prime to
  `p` (`hcop`), and that `IsUpperDoubling J¹ J H¹ U θ` holds or `[(J ∩ U) J¹ : J¹] = 2` and
  `p = 2` (`hdbl`; `IsUpperDoubling` is defined in `MaximalOrderBetaExtension.Extension`).
  Then `LineData S q θ U⁻ M U` holds.

## Proof

`isIwahoriFactorization_simpleJGroup_one`: the factorization is
`simpleJGroup_exists_lower_levi_upper` of the module `CentralizerIdempotentBlocks` at `k = 1`;
`M` normalizes `U` and `U⁻` by `conj_mem_upperUnipotent` and `conj_mem_lowerUnipotent` of
`IdempotentBlockFactorization`. `diagonalUnit_mem_centralizerUnitGroup` expands
`d = ∑ i, ε i t^{a i}` (`diagonalUnit_val`).

`exists_longest`: for the matrix units `e i j ∈ 𝔅` of the line decomposition, the longest Weyl
element `w₀ = ∑ i, e (R - 1 - i) i` (`longest e`, `IsMatrixUnits.longestUnit` of the module
`MatrixUnitBlocks`) satisfies `w₀² = 1` and lies in `𝔅`. Hence
`w₀ ∈ U(𝔅) ⊆ J` (the Library theorem `relativeUnitFiltration_le_simpleJ`), and the conjugation
properties are `longestUnit_conj_mem_lowerUnipotent` and
`longestUnit_inv_conj_mem_upperUnipotent` of `MatrixUnitBlocks`.

`exists_cartan_contracting`: the field `cartan` of the line decomposition writes `y = k₁ d k₂`
with `k₁, k₂ ∈ U(𝔅) ⊆ J`. The three contraction properties are
`simpleJGroup_diagonalUnit_conj_mem_upper`, `simpleJGroup_diagonalUnit_conj_mem_levi` and
`simpleJGroup_diagonalUnit_inv_conj_mem_lower` of `CentralizerIdempotentBlocks` at `k = 1`. They
apply because `t ∈ 𝔅` commutes with the `ε i` and normalizes the lattice chain.
`diagonalUnit_conj_mem_simpleJ_upper` is the same upper contraction at `k = 0`, applied to
`U(𝔅) ⊆ J`.

`diagonalUnit_mul_eq_of_mem_levi`: `g ∈ U(𝔅)` commutes with `β`, hence with `t`
(`commute_centralizer`), and `g ∈ M` commutes with each `ε i`. Hence `g` commutes with every
`ε i t^{a i}`.

`exists_pow_mem_simpleJGroup_one_of_mem_levi`: take `e` from the field `corner_pow`. For
`g ∈ U(𝔅) ∩ M`, the corner element `ε k g ε k = ε k g` has the corner inverse `ε k g⁻¹`, so
`ε k g^e = (ε k g ε k)^e = ε k + t z_k` with `z_k ∈ 𝔅`. Summing over `k` gives
`g^e - 1 = t ∑ k, z_k`, which lies in `𝔓` (`endFiltration 1`) because `t ∈ 𝔓_𝔅`. Hence
`g^e ∈ U¹(𝔄)` and `g^e ∈ 𝔅`. The Library defines `J¹` as the subgroup generated by the
`g ∈ U¹(𝔄)` with `g ∈ 𝔍` (`simpleJCarrier`), and `𝔅 ≤ 𝔍` (`𝔍 = simpleJLattice` is a sum with
`𝔅` as its first summand). So `g^e` is one of these generators.

`intertwiningDomain_le_closure_contractingGenerators_diagonalUnit` applies
`intertwiningDomain_le_closure_contractingGenerators` of the module
`MaximalOrderBetaExtension.Generation` with `L = U⁻`. Its hypotheses are, in order:
`diagonalUnit_mem_centralizerUnitGroup`; `diagonalUnit_conj_mem_simpleJ_upper`; the fact that
`d ∈ M` (`diagonalUnit_mem_blockLevi`) normalizes `U⁻`; the two Levi lemmas above; and the
generation of `U(𝔅) ∩ d⁻¹ U(𝔅) d` (`intertwiningDomain_le_closure_of_isLineDecomposition` of
the module `MaximalOrderBetaExtension.LineGeneration`).

`lineData` assembles the fields of `LineData`. The field `iwahori` is
`isIwahoriFactorization_simpleJGroup_one`, and `trivial_lower`, `trivial_upper` are
`simpleCharacter_eq_one_of_mem_lowerUnipotent` and `simpleCharacter_eq_one_of_mem_upperUnipotent`
of `CentralizerIdempotentBlocks`. The field `cartan` combines `exists_cartan_contracting` with
`intertwiningDomain_le_closure_contractingGenerators_diagonalUnit`, and `longest` is
`exists_longest`. The fields `coprime` and `doubling` are the hypotheses `hcop` and `hdbl`.

## Relation to the literature

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, prove in Proposition (5.2.7), printed
pp. 170–175 (PDF page = printed page + 12), that every `y ∈ B^×` intertwines the representation
`κ` of Theorem (5.2.3) when `𝔅` is maximal. They reduce to `y` diagonal with respect to an
`𝔬_E`-basis identifying `𝔅` with `M(R, 𝔬_E)`, with exponents `a_1 ≥ ⋯ ≥ a_R` (5.2.8), and then
use the block order attached to `y` (5.2.9), Lemmas (5.2.10)–(5.2.11) and Proposition (7.2.11).
The present module supplies the group theory for a different argument, carried out in the module
`MaximalOrderBetaExtension.Assembly`, which uses the decomposition of `V` into `E`-lines.

For the line idempotents, the factorization `J¹ = (J¹ ∩ U⁻)(J¹ ∩ M)(J¹ ∩ U)` and the triviality
of `θ` on `H¹ ∩ U^±` come from the module `CentralizerIdempotentBlocks`
(`simpleJGroup_exists_lower_levi_upper`, `simpleCharacter_eq_one_of_mem_lowerUnipotent`,
`simpleCharacter_eq_one_of_mem_upperUnipotent`), whose results hold for every complete family of
orthogonal idempotents of `𝔅`. They are analogues of two results of BK93 for an `E`-decomposition
of `V` subordinate to `𝔅` in the sense of Definition (7.1.1), printed p. 208: Theorem (7.1.14),
printed p. 213, the Iwahori decompositions of `H`, `H¹`, `J`, `J¹` relative to the parabolic
subgroup of such a decomposition, and Proposition (7.1.19), printed p. 214, on the restrictions
of a simple character `θ ∈ C(𝔄, 0, β)` to `H¹ ∩ U^±` (trivial) and to `H¹ ∩ M`. These results of
BK93 do not apply to the line decomposition itself: by (7.1.1) the number of summands of a
decomposition subordinate to `𝔅` divides the period `e(𝔅 | 𝔬_E)`, which is `1` for a maximal
order, so a decomposition into `R ≥ 2` lines is not subordinate to `𝔅`.

The Cartan decomposition in the form (5.2.8) is the field `cartan` of the line decomposition,
obtained from `Stratum.exists_centralizer_cartan` of the module `MaximalCentralizerCartan`, and
`exists_cartan_contracting` shows that its diagonal factor contracts the factorization. The
generation of `J ∩ d⁻¹ J d` by the listed elements and the power condition on `U(𝔅) ∩ M` have no
separate counterpart in BK93.
