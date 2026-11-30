# The noncuspidal depth-zero step of BK93 (8.1.5) from (5.2.5)

Module: `Langlands.BushnellKutzko.ZeroDepthNonCuspidalStepReduction`.

Source: C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via
compact open subgroups* (1993), proof of (8.1.5), printed p. 269 (PDF p. 281),
with Lemma (8.1.6), printed pp. 269–270 (PDF pp. 281–282).

## Main results

- `ZeroDepthNonCuspidalStepReductionStatement` is the implication
  `NestedBetaExtensionInductionStatement → ZeroDepthNonCuspidalStepStatement`.
  The nested statement is used at the universe levels `uF, uF, 0, 0, 0`:
  the vector space is `Fin n → F` and the representations of the compact open
  subgroups act on spaces `Fin d → ℂ`, as in `ZeroDepthNonCuspidalStepStatement`.
  `NestedBetaExtensionInductionStatement` is the nested-order form of the
  existence part of BK93 (5.2.5), with the equivalence of the coinduced
  representations of `U(𝔅') U¹(𝔄')`.
- `zeroDepthNonCuspidalStepReduction` proves
  `ZeroDepthNonCuspidalStepReductionStatement`. This module does not prove
  `NestedBetaExtensionInductionStatement`.
- `zeroDepthNonCuspidalStep_of_inputs` proves
  `ZeroDepthNonCuspidalStepStatement` from four hypotheses:
  - `SimpleCharacterTransferStatement`, the transfer of simple characters
    between two simple strata with the same `β` (BK93 (3.6.1); printed p. 269
    cites it as (3.6.2));
  - `NestedBetaExtensionInductionStatement`;
  - `ParabolicRefinementInput`, defined in this module;
  - `LayerReductionSurjectiveInput`, defined in this module.

`zeroDepthNonCuspidalStepReduction` applies `zeroDepthNonCuspidalStep_of_inputs`
to the following proofs of the three hypotheses other than the nested one:

- `SimpleCharacterTransferStatement`: `simpleCharacterTransferReduction`
  applied to `pureStratumSimpleApproximation`, `simpleStratumGroupProperties`,
  `simpleCharacterRestrictionTheorem` and `simpleCharacterChoice`;
- `ParabolicRefinementInput`: `parabolicRefinementInput`;
- `LayerReductionSurjectiveInput`: `layerReductionSurjectiveInput`.

The main proof takes the two inputs defined here as hypotheses, instead of
calling the theorems that prove them, because elaborating those calls inside
the long proof exceeds the heartbeat limit.

## The two inputs defined here

Both are propositions quantified over a nonarchimedean local field `F` in the
universe `uF`, a natural number `n` and a simple stratum `S = [𝔄, n, 0, β]`
in `F^n`. As in `ZeroDepthNonCuspidalStepStatement`, `E = F[β]`
(`elementAlgebra S.b`) with its field structure, `L_E` is the `𝔬_E`-lattice
chain `S.chain.subfieldChain E` of `𝔅 = 𝔄 ∩ End_E(F^n)`, and
`b i` is a basis over `k_E` of the layer `L_E,i / L_E,i+1` of rank
`rank i`, for `0 ≤ i < e(L_E)`. The layer reduction
`L_E.layerReduction b : U(𝔅) → ∏_i GL(rank i, k_E)` takes an element to its
matrices on the layers.

- `ParabolicRefinementInput`: if `S.r = 0`, then for every layer index `i₀`
  and every block shape `B` of `rank i₀` whose parabolic subgroup over `k_E`
  is proper, there is a stratum `T` in `F^n` such that
  - `T` is simple, `T.r = 0` and `T.b = S.b`;
  - `S.chain.period < T.chain.period`;
  - every lattice of `S.chain` is a lattice of `T.chain`;
  - every `u ∈ U(𝔅)` whose image in `End_F(F^n)^×` under
    `S.chain.relativeUnitFiltrationEquiv` lies in
    `U¹(𝔅_T) = relativeUnitFiltration T.chain S.b 1` has layer reduction
    `1` at every layer `i ≠ i₀`, and at `i₀` it lies in the unipotent
    radical `B.unipotentSubgroup k_E`.

  This is the order `𝔄'` of printed p. 269: there `𝔅' ⊂ 𝔅` is the
  hereditary `𝔬_E`-order such that the parabolic subgroup is the image of
  `U(𝔅')` in `U(𝔅)/U¹(𝔅)` and its unipotent radical is the image of
  `U¹(𝔅')`. Only the containment of the image of `U¹(𝔅')` in the unipotent
  radical is used.
- `LayerReductionSurjectiveInput`: `L_E.layerReduction b` is surjective. This
  is half of the identification `U(𝔅)/U¹(𝔅) = GL(m_1, k_E) × ⋯ × GL(m_e, k_E)`
  at the top of printed p. 269.

## Proofs of the two inputs

- `parabolicRefinementInput` is `exists_zeroDepth_parabolicRefinement` of
  `Langlands.BushnellKutzko.ZeroDepthParabolicRefinement`, with `V = Fin n → F`,
  keeping the conjuncts listed above. That theorem assumes only that the image
  of `u` lies in `T.chain.unitFiltration 1`; membership in
  `relativeUnitFiltration T.chain S.b 1`, the intersection of the centralizer
  of `β` with `T.chain.unitFiltration 1`, implies it.
- `layerReductionSurjectiveInput` is `LatticeChain.layerReduction_surjective`
  of `Langlands.BushnellKutzko.LevelZeroLayerReductionSurjective`, for a lattice
  chain over a discrete valuation ring, applied to `L_E` over `𝔬_E`
  (`subfieldIntegers_isDiscreteValuationRing`).

## Representation-theoretic lemmas

Here `G` is an arbitrary group and all representations are complex.

- `exists_eq_smul_id_of_isIrreducible`: Schur's lemma; a self-intertwiner of
  a finite-dimensional irreducible representation is a scalar, from
  `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`.
- `eq_bot_or_eq_top_of_equiv_comp`: if `ξ` is equivalent to the pullback of an
  irreducible representation `τ` along a surjective homomorphism, a subspace
  stable under `ξ` is `0` or everything. Its image under the equivalence is a
  subrepresentation of `τ`.
- `exists_apply_tmul_ne_zero`: if every `ξ`-stable subspace is `0` or
  everything and `f` is a nonzero intertwining map from `κ ⊗ ξ` to `ρ`, then
  for every nonzero `w` there is `u` with `f (u ⊗ w) ≠ 0`. The vectors `w'`
  with `f (u ⊗ w') = 0` for all `u` form a `ξ`-stable subspace, which is not
  everything since `f ≠ 0`.

## Containment of a simple character

`containsSimpleCharacter_of_r_eq_zero`: for a simple stratum `T` with
`T.r = 0` and a defining-sequence choice `q`, a character
`θ ∈ C(𝔄_T, 0, β)` of `H¹(β, 𝔄_T)` with `ContainsAutCharacter π θ` gives
`ContainsSimpleCharacter ψF π T`.

## The proof of `zeroDepthNonCuspidalStep_of_inputs`

Let the data of `ZeroDepthNonCuspidalStepStatement` be given, with the
equivalence `e` between `ξ` on `U(𝔅)` and the inflated tensor product
`⊗ σ_i`, the noncuspidal factor `σ_{i₀}` and the nonzero intertwining map
`f : κ ⊗ ξ → π`.

1. Unfolding `FiniteGeneralLinear.IsCuspidal` gives a block shape `B` with
   proper parabolic and a nonzero vector `v₀` of `σ_{i₀}` fixed by
   `B.unipotentSubgroup`. `ParabolicRefinementInput` gives the stratum `T`,
   whose period is larger than that of `S`.
2. `Stratum.exists_exact_definingSequenceChoice` with
   `pureStratumSimpleApproximation` gives a defining-sequence choice `q'` for
   `T`. `SimpleCharacterTransferStatement` at depth `0` gives
   `θ' ∈ C(𝔄_T, 0, β)` agreeing with `θ` on
   `H¹(β, 𝔄) ∩ H¹(β, 𝔄_T)`. `heisenbergRepresentation_of`, applied to
   `simpleCharacterPairing`, `simpleCharacterIntertwining` and
   `simpleStratumGroupProperties`, gives a Heisenberg representation `η'`
   of `J¹(β, 𝔄_T)` over `θ'`, on which `H¹(β, 𝔄_T)` acts by the scalars
   `θ'`.
3. `NestedBetaExtensionInductionStatement`, with `S` as the coarser and `T`
   as the finer stratum, gives a representation `κ'` of `J(β, 𝔄_T)` extending
   `η'` and an equivalence between the representations of
   `Γ = U(𝔅_T) U¹(𝔄_T)` coinduced from `κ` restricted to
   `P = U(𝔅_T) J¹(β, 𝔄)` and from `κ'`. The containments `P ≤ J(β, 𝔄)`,
   `P ≤ Γ` and `J(β, 𝔄_T) ≤ Γ` are
   `relativeUnitFiltration_sup_simpleJGroup_le_simpleJ`,
   `relativeUnitFiltration_sup_simpleJGroup_le_sup_unitFiltration` and
   `simpleJ_le_relativeUnitFiltration_sup` of
   `Langlands.BushnellKutzko.NestedStratumGroups`.
4. Choose nonzero vectors `w_i` of the `σ_i`, with `w_{i₀} = v₀`, and let `w`
   be the image of `⊗ w_i` under the inverse of `e`. It is nonzero, since a pure
   tensor of nonzero vectors is nonzero (`tprod_ne_zero_of_forall_ne_zero` of
   `Langlands.BushnellKutzko.LevelZeroRefinement`). By the
   last property of `T`, every element of `U¹(𝔅_T)` acts trivially on the
   layers `i ≠ i₀` and through the unipotent radical on the layer `i₀`, so it
   fixes `⊗ w_i`. Hence `ξ` fixes `w` on `U¹(𝔅_T)`.
5. `LayerReductionSurjectiveInput`, `FiniteTensor.isIrreducible_external`
   with Schur's lemma for the `σ_i`, and `eq_bot_or_eq_top_of_equiv_comp`
   show that every `ξ`-stable subspace is `0` or everything. By
   `exists_apply_tmul_ne_zero`, the linear map `φ (u) = f (u ⊗ w)` is
   nonzero.
6. An element of `P ∩ U¹(𝔄_T)` is a product `c j` with `c ∈ U¹(𝔅_T)` and
   `j ∈ J¹(β, 𝔄)` (`exists_mul_of_mem_sup_simpleJGroup`). Both fix `w`,
   since `ξ` is trivial on `J¹(β, 𝔄)`, so `φ` intertwines `κ` and `π` on
   `P ∩ U¹(𝔄_T)`.
7. `Langlands.Clifford.exists_eigenvector_of_coind_equiv`, with `K = U¹(𝔄_T)`,
   `J = J(β, 𝔄_T)`, `H = H¹(β, 𝔄_T)` and `χ = θ'`, gives a nonzero vector `v`
   of `π` with `π (h) v = θ' (h) v` for `h ∈ H¹(β, 𝔄_T)`. Its hypotheses hold:
   `Γ = U¹(𝔄_T) U(𝔅_T)` (`coe_relativeUnitFiltration_sup_unitFiltration_one`)
   and `U(𝔅_T) ≤ J(β, 𝔄_T)`; `P ∩ U¹(𝔄_T)` has finite index in `U¹(𝔄_T)`
   because `P` contains some `U^k(𝔄_T)` with `k ≥ 1`
   (`exists_unitFiltration_le_simpleJGroup_of_refinement`); and
   `J(β, 𝔄_T)` has finite index in `Γ` because it contains `U(𝔅_T)` and some
   `U^k(𝔄_T)` (`exists_unitFiltration_le_simpleHGroup_one`,
   `relIndex_ne_zero_of_forall_mul`).
8. `containsSimpleCharacter_of_r_eq_zero` concludes that `π` contains a
   simple character of `T`.

## Relation to the source

The source takes the parabolic subgroup minimal, so that `ξ` restricted to it
contains the inflation of a cuspidal representation, and it shows that `π`
contains `κ` restricted to `U¹(𝔅') J¹(β, 𝔄)`. Lemma (8.1.6) then compares the
representations of `U¹(𝔄')` induced from it and from `η'`, by (5.2.14) and
the Mackey restriction formula. The proof here does not use minimality of
the parabolic subgroup, irreducibility of the induced representations or the
Mackey formula. It works with the larger group `Γ = U(𝔅') U¹(𝔄')`, where
`NestedBetaExtensionInductionStatement` supplies the equivalence, and with a
vector of `ξ` fixed by `U¹(𝔅')`. Frobenius reciprocity is replaced by the
finite coset sums of `Langlands.Representation.Clifford.CoinductionEigenvector`.
