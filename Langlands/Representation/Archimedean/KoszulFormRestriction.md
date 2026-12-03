# Restricting alternating forms on `𝔰𝔩_n(ℂ)` to a block of matrix units

This module connects the alternating forms `ω : 𝔰𝔩_n(ℂ)^i → W` of
`SpecialUnitaryRegularHarmonicStatement`, given as Mathlib `AlternatingMap`s with
the Koszul differential written with `Fin.removeNth`, to the value tables of
`KoszulHarmonicCore`. Fix a block `A ⊆ Fin n` and a tuple `y` of `i` index pairs `(a, b)` with
`a`, `b` in different blocks. Let `S` be the set of slots `m` with `(y m).1 ∈ A` (so
`(y m).2 ∉ A`). Freeze the arguments `E_{y m}`, `m ∉ S`, and let the arguments in the slots
of `S` run over the matrix units `E_{ab}`, `a ∈ A`, `b ∉ A`. The resulting function of `#S`
index pairs is alternating and block-supported. When `ω` is killed by the projected
differential and contraction described below, the restriction satisfies `hd` and `hd'`
of `IsGLFamily.kostantOp_formOp_eq`. For a regular weight family `f = glExtension σ c`,
this gives `ω (E_{y 0}, …, E_{y (i-1)}) ∈ isoSum A f l #S`
(`IsRegularWeightFamily.mem_isoSum_of_alternating`). All declarations are in namespace
`Langlands.Archimedean`.

## Removing an argument of an alternating map

- `removeNth_zero_cons`: removing the first argument of `(v, X)` gives `X`.
- `alternatingMap_apply_removeNth_succ_cons`:
  `ω (removeNth (m + 1) (v, X)) = (-1)^m ω (update X m v)`. The tuple on the left is
  `update X m v` composed with the cycle `(Fin.cycleRange m)⁻¹`, of sign `(-1)^m`.
- `apply_proj_eq_sum_update`: let `proj` be a linear endomorphism of `𝔰𝔩_n(ℂ)` and let `ω` be
  closed for `x ↦ ∑_j (-1)^j σ(proj(x_j)) ω(x_0, …, x̂_j, …, x_i)`. Then
  `σ(proj v)(ω X) = ∑_m σ(proj(X m))(ω (update X m v))`: evaluate the closedness condition at
  `(v, X)` and use the previous item.

## Block restriction of tuples

- `blockUnit A β`: the matrix unit `slMatrixUnit n a b` for `β = (a, b)` with `a ∈ A`, `b ∉ A`,
  and `0` for the other pairs (`blockUnit_of_mem`, `blockUnit_of_not_mem`).
- `slotTuple A S y z : Fin i → 𝔰𝔩_n(ℂ)` for `z : Fin #S → Fin n × Fin n`: the entry
  `blockUnit A (z (κ m))` in a slot `m ∈ S`, numbered by `κ = S.equivFin`, and
  `slMatrixUnit n (y m).1 (y m).2` in the other slots (`slotTuple_coe`, `slotTuple_of_not_mem`).
- `slotTuple_comp_perm`: permuting `z` permutes the slots of `S` by the permutation
  `Equiv.Perm.ofSubtype` of `Fin i` induced through `κ`; `slotTuple_update`: changing
  `z k` to a pair `(a, b)` in `A × Aᶜ` puts `E_{ab}` into slot `κ⁻¹ k`.
- `isAltForm_slotTuple`: `z ↦ ω (slotTuple A S y z)` is alternating (`IsAltForm`). The induced
  permutation has the same sign (`Equiv.Perm.sign_ofSubtype`).
- `isBlockSupported_slotTuple`: it is supported on tuples of pairs in `A × Aᶜ`
  (`IsBlockSupported`): if some `z k` is not such a pair, the corresponding argument is `0`.

## Closedness of the restricted forms

Let `proj` keep the matrix units `E_{ab}` with `a ∈ A`, `b ∉ A` and kill those with `a ∉ A`,
`b ∈ A` (hypothesis `hproj`), and let every pair `y m` have its indices in different blocks.

- `ne_of_mem_of_not_mem'`, `not_sameBlock_of_mem`: a pair in `A × Aᶜ` has distinct indices in
  different blocks.
- `glExtension_apply_slotTuple`: if `ω` satisfies the closedness condition `hd` for `proj`,
  then the restricted function satisfies the hypothesis `hd` of
  `IsGLFamily.kostantOp_formOp_eq` for `glExtension σ c`. Apply `apply_proj_eq_sum_update` with
  `v = E_{ab}`: the frozen slots `m ∉ S` contribute nothing since `proj` kills `E_{y m}`, and
  `glExtension σ c a b = σ(E_{ab})` for `a ≠ b`.
- `sum_glExtension_slotTuple_update`: if `ω` satisfies the contraction condition `hd'`
  (`∑_{a ∈ A, b ∉ A} σ(E_{ba}) ω(…, E_{ab}, …) = 0` in every slot), the restricted function
  satisfies the hypothesis `hd'` of `IsGLFamily.kostantOp_formOp_eq`, by `slotTuple_update`.

## Values of closed alternating forms

In `IsRegularWeightFamily.mem_isoSum_of_alternating`, assume
`IsRegularWeightFamily (glExtension σ c) l` and let `ω` satisfy `hd` for `proj` as above
and `hd'`. For every tuple `y` of index pairs in different blocks the conclusion is
`ω (E_{y 0}, …, E_{y (i-1)}) ∈ isoSum A (glExtension σ c) l #{m | (y m).1 ∈ A ∧ (y m).2 ∉ A}`.
The tuple of matrix units is `slotTuple A S y (y ∘ κ⁻¹)`, so this is
`IsRegularWeightFamily.mem_isoSum_of_harmonic` applied to the restricted function.
