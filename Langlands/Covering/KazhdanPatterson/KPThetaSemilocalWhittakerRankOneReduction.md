# Rank one of the semilocal Whittaker coefficient from its spherical case

`kpThetaSemilocalWhittakerRankOne_of_inputs` derives
`KPThetaSemilocalWhittakerRankOneStatement` from three statements:
`KPThetaFiniteComponentStatement`, `KPExceptionalResidueStatement` and
`KPThetaSphericalWhittakerRankOneStatement` (module
`Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneStatement`, the case of the
target for vectors spherical at the finite places outside `S`). The properties version
`kpThetaSemilocalWhittakerRankOneProperties_of_inputs` takes the rational lift `σ` as a parameter.

The reduction formalizes one step in the proof of Theorem II.2.5 (b) of Kazhdan and Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), §II.2, p. 126. That step passes from vectors of
`V_θ` spherical outside `S` to all vectors of `V_θ`. It adds one finite place `w ∉ S` at a time
and uses hypothesis (b), uniqueness of Whittaker functionals at `w`. The source states this step
briefly; the module spells it out as follows.

Notation: `D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, `W` a
subspace of functions on `D.cocycle.Extension` (in the end the span `V_θ` of the residues
`θ '' 𝓕₀(ω)`), `j_v = WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding` the inclusion of the local
cover at a finite place `v`, `W_ψ(f)(e)` the Whittaker coefficient `borelWhittakerCoefficient`
of `f` at `e`. A *joint intertwiner* for realizations `R v`, `v ∈ S`, is a linear map
`T : ⊗_{v ∈ S} V(R v) → W` intertwining the action of the local cover at each `v ∈ S` on the
factor at `v` with right translation by `j_v`. Here `⊗_{v ∈ S} V(R v)` is the plain
`PiTensorProduct` with the slot actions `TensorIsotypy.slotRep`, not
`KPRealizationTensorSpace`.

## General lemmas

- `exists_dual_forall_eq_mul_of_monotone`: let `coef t`, `t : τ`, be linear forms on `Y`, and let
  `adm t A` be conditions on finite sets `A` that are monotone in `A` and such that every `t`
  satisfies `adm t A` for some `A`. Suppose that for every `A` there is a form `L_A` with each
  `coef t` (`adm t A`) a multiple of `L_A`. Then one form `L` works for all `t`. Proof: if every
  `coef t` vanishes, take `L = 0`. Otherwise fix `t₀` with `coef t₀ ≠ 0` and a set `A₀` admitting
  it, and take `L = L_{A₀}`. For `t` admitted by `A`, both `coef t₀` and `coef t` are multiples of
  `L_{A₀ ∪ A}`, the first with a nonzero scalar. So `coef t` is a multiple of `coef t₀`, which is
  a multiple of `L_{A₀}`.
- `placeCoordinate_eq_one_of_mem_liftedLevelAway`: elements of `D.liftedLevelAway X` have
  trivial coordinate at the places of `X`. `liftedLevelAway_anti`: `D.liftedLevelAway X` shrinks
  as `X` grows. `liftedLevelAway_inl_le`: the levels at the infinite places are trivial, so the
  lifted level away from `Sum.inl '' X` lies in the lifted level away from every set of places
  whose finite places lie in `X`.
- `rightTranslation_comm_kpFinitePlaceAdelicEmbedding`: right translation by an element with
  trivial coordinate at `v` commutes with right translation by `j_v(g)`.
- `exists_finset_placeCoordinate_mem_adelicTameLinearLevel`: every element `e` of the adelic
  cover has coordinate in `adelicTameLinearLevel … (r + 1) (.inl v)` at every finite place `v`
  outside a finite set.
- `kpBorelWhittakerCoefficient_add`, `kpBorelWhittakerCoefficient_smul`: the Whittaker coefficient
  is linear on continuous rationally invariant functions.

## The rank-one property relative to a finite set `A`

`KPWhittakerRankOneAt … W ψ S pl R A` (for a finite set `S` of finite places, a set `A` of finite
places and realizations `R v`, `v ∈ S`) asserts the following. There is a linear form `L` on
`⊗_{v ∈ S} V(R v)` such that `y ↦ W_ψ(T y)(e)` is a multiple of `L` for every joint intertwiner
`T` into `W` and every `e`, provided that:

- every `T y` is right invariant under `D.liftedLevelAway (Sum.inl '' (S ∪ A))`;
- `e` has trivial coordinate at the places of `S`;
- `e` has coordinate in `adelicTameLinearLevel … (r + 1) (.inl v)` at the finite places
  `v ∉ S ∪ A`.

The place of the factor indexed by `i : S` is `pl i`; the rank-one property proper is the case
`pl = Subtype.val`. Other expressions for the same map, such as
`i ↦ ↑(TensorIsotypy.insertIncl w i)`, are allowed: then the realizations
`i ↦ Rp (TensorIsotypy.insertIncl w i)`, restricted from `insert w S`, can be used without
rewriting the type of the tensor product. `kpWhittakerRankOneAt_congr` changes `pl` and `R` along
equalities. `kpWhittakerRankOneAt_of_union_eq`: the property depends on `A` only through `S ∪ A`.

`KPWhittakerRankOneAway … W ψ A` asserts `KPWhittakerRankOneAt` with `pl = Subtype.val` for every
finite set `S` of finite places containing the finite places `v` with `|n|_v ≠ 1` and every
choice of realizations at the places of `S`.

## Adding one place

- `exists_insertTensor_eq_mul_of_whittaker`: let `w ∉ S` and let `Rp` be realizations at the
  places of `insert w S`. Assume that the Whittaker functionals of `Rp w` (`kpWhittakerFunctionals`)
  form a space of dimension `1`. If a form `Lp` on `⊗_{v ∈ insert w S} V(Rp v)` transforms by the
  Whittaker character under the Whittaker subgroup at `w`, acting on the factor at `w`, then
  `Lp(y ⊗ u) = ℓ u · L y` for forms `ℓ` on `V(Rp w)` and `L` on `⊗_{v ∈ S} V(Rp v)`. Proof: for
  each `y`, `u ↦ Lp(y ⊗ u)` is a Whittaker functional, and
  `TensorIsotypy.exists_eq_mul_of_flip_mem` applies to the bilinear map
  `(u, y) ↦ Lp(y ⊗ u)` (`TensorIsotypy.insertBilinear`).
- `apply_slotRep_eq_kpWhittakerCharacter_mul`: let `T` be a joint intertwiner into continuous
  rationally invariant functions and `e` have trivial coordinate at `v ∈ S`. If
  `y ↦ W_ψ(T y)(e)` is a nonzero multiple of `L`, then `L` transforms under the Whittaker
  subgroup at `v` by the Whittaker character. This is the Whittaker transformation lemma of the
  module `KPThetaSemilocalWhittakerTransformation`, with the nonzero scalar cancelled.
- `exists_borelWhittakerCoefficient_insertTensor_eq_mul`: let `w ∉ S`, with Whittaker functionals
  of dimension `1` at `w`. Let `E` be a set of elements with trivial coordinate at `w` and `Lp` a
  form such that `z ↦ W_ψ(m z)(e)` is a multiple of `Lp` for every joint intertwiner `m` for
  `insert w S` and `e ∈ E`. Then there are `ℓ`, `L` such that each coefficient
  `(u, y) ↦ W_ψ(m(y ⊗ u))(e)` is a multiple of `ℓ u · L y`. If all these coefficients vanish,
  take `ℓ = L = 0`. Otherwise `Lp` satisfies the Whittaker relation at `w` by the previous lemma,
  and `exists_insertTensor_eq_mul_of_whittaker` applies.
- `exists_borelWhittakerCoefficient_eq_mul_of_mem_span`: under the conclusion of the previous
  lemma for an `e'`, let `T` be in the span of the maps `y ↦ m(y ⊗ u)` and `p` in the local cover
  at `w`. Then `y ↦ W_ψ(T y)(e' · j_w(p))` is a multiple of `L`. Indeed, by intertwining,
  `W_ψ(m(y ⊗ u))(e' · j_w(p)) = W_ψ(m(y ⊗ p·u))(e')`, which is a multiple of `ℓ(p·u) · L y`.
- `kpWhittakerRankOneAt_insert`: assume that
  - `W` consists of continuous rationally invariant functions and is stable under right
    translation;
  - `W` is isotypic for the local covers at every finite set of places, with irreducible
    realizations satisfying Schur's lemma;
  - the Whittaker functionals at `w ∉ S` form a space of dimension `1`.

  If `KPWhittakerRankOneAt` holds for `insert w S`, realizations `Rp` and the set `A`, then it
  holds for `S`, the restriction of `Rp` to `S` and the set `insert w A`. Proof:
  1. Let `X = S ∪ insert w A` and `W' ⊆ W` the vectors right invariant under the lifted level
     away from `X`. This lifted level commutes with the actions `j_v`, `v ∈ insert w S`, so
     `TensorIsotypy.inf_fixedVectors_le_range_jointEval` makes `W'` isotypic for `insert w S`.
     The hypothesis applies to joint intertwiners into `W'`, since `insert w S ∪ A = X`.
  2. `exists_borelWhittakerCoefficient_insertTensor_eq_mul` gives forms `ℓ` and `L`.
  3. Let `T` be a joint intertwiner for `S` into `W'` and `e` as in the property for
     `insert w A`. Write `e = e' · j_w(p)` with `e'` trivial at `w`. By
     `TensorIsotypy.mem_span_comp_insertTensor`, `T` is in the span of the maps
     `y ↦ m(y ⊗ u)` with `m` a joint intertwiner for `insert w S` into `W'`.
  4. `exists_borelWhittakerCoefficient_eq_mul_of_mem_span` makes `y ↦ W_ψ(T y)(e)` a multiple of
     `L`.
- `kpWhittakerRankOneAway_insert`: under the same hypotheses on `W`, with Whittaker functionals of
  dimension `1` at every finite place `v` with `|n|_v = 1`, `KPWhittakerRankOneAway … A` implies
  `KPWhittakerRankOneAway … (insert w A)`. Fix `S` and realizations `R`. If `w ∈ S`, then
  `S ∪ insert w A = S ∪ A` (`kpWhittakerRankOneAt_of_union_eq`). Otherwise `|n|_w = 1`. Extend
  `R` to `insert w S` by a realization at `w` and apply `kpWhittakerRankOneAt_insert`, then
  `kpWhittakerRankOneAt_congr`.
- `kpWhittakerRankOneAway_finset`: from the case `A = ∅`, the property holds for every finite set
  `A` (`Finset.induction_on` with `kpWhittakerRankOneAway_insert`).

## Removing the finite set `A`

- `exists_finset_forall_mul_eq_of_mem_jointIntertwiners`: let `W` be stable under right
  translation, with every element right invariant under the lifted level away from some finite
  set of places, and let the realizations at the places of `S` be irreducible and satisfy Schur's
  lemma. Then for every joint intertwiner `T` into `W` there is a finite set `A` with every `T y`
  right invariant under the lifted level away from `S ∪ A`. Choose `y₀` with `T y₀ ≠ 0` and `A`
  from the level of `T y₀` (the finite places of that level's set of places;
  `liftedLevelAway_inl_le`). For `k` in the lifted level away from `S ∪ A`, the map
  `y ↦ T y (· k) - T y` is a joint intertwiner vanishing at `y₀`. It is zero by
  `TensorIsotypy.eq_zero_of_apply_eq_zero`.
- `exists_dual_forall_borelWhittakerCoefficient_eq_mul`: under these hypotheses, if
  `KPWhittakerRankOneAt` holds for `S`, `R` and every finite set `A`, then one form `L` on
  `⊗_{v ∈ S} V(R v)` makes `y ↦ W_ψ(T y)(e)` a multiple of `L` for every joint intertwiner `T`
  into `W` and every `e` trivial at the places of `S`. This is
  `exists_dual_forall_eq_mul_of_monotone`, indexed by pairs `(T, e)`. The admitting set is found by
  the previous lemma and `exists_finset_placeCoordinate_mem_adelicTameLinearLevel`.
- `kpWhittakerRankOneAway_empty_of_spherical`: the conclusion of
  `KPThetaSphericalWhittakerRankOneProperties` (for `W = V_θ`) gives
  `KPWhittakerRankOneAway … ∅`. The two properties have the same hypotheses on `T` and `e` for
  `A = ∅`; the slot actions on `KPRealizationTensorSpace R` agree with `TensorIsotypy.slotRep`
  (`kpRealizationTensorRep_eq_slotRep`).
- `exists_dual_kpRealizationTensorSpace_of_tensor`: transports the conclusion of
  `exists_dual_forall_borelWhittakerCoefficient_eq_mul` to the form used in
  `KPThetaSemilocalWhittakerRankOneProperties`, with `KPRealizationTensorSpace R` and
  `kpRealizationTensorRep`.

## Main theorems

`kpThetaSemilocalWhittakerRankOneProperties_of_inputs`: for the number field cover built from the
Hilbert symbol (`hcoeff`), the properties `KPThetaFiniteComponentProperties`,
`KPExceptionalResidueProperties` and `KPThetaSphericalWhittakerRankOneProperties` imply
`KPThetaSemilocalWhittakerRankOneProperties`. Proof, for `W = V_θ`:

1. The residue properties make every element of `W` continuous, rationally invariant and of
   finite level. So every element is right invariant under the lifted level away from a finite
   set of places
   (`exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel`).
2. `W` is stable under right translation.
3. The realizations are irreducible and satisfy Schur's lemma
   (`KPFinitePlaceRealization.isIrreducible_rep`, `KPFinitePlaceRealization.exists_eq_smul_id`).
4. The finite-component properties make `W` isotypic at every finite set of places
   (`KPFinitePlaceRealization.le_iSup_factorIntertwiners`).
5. Hypothesis (b) of the target gives Whittaker functionals of dimension `1` at the finite places
   `v` with `|n|_v = 1`.
6. Every finite place has a realization (`nonempty_kpFinitePlaceRealization_of_irreducible`).
7. Then `kpWhittakerRankOneAway_empty_of_spherical`, `kpWhittakerRankOneAway_finset`,
   `exists_dual_forall_borelWhittakerCoefficient_eq_mul` and
   `exists_dual_kpRealizationTensorSpace_of_tensor` give the conclusion.

`kpThetaSemilocalWhittakerRankOne_of_inputs`: the statements `KPThetaFiniteComponentStatement`,
`KPExceptionalResidueStatement` and `KPThetaSphericalWhittakerRankOneStatement` imply
`KPThetaSemilocalWhittakerRankOneStatement`. It instantiates the previous theorem; the first two
statements are applied to rank `r + 1`.
