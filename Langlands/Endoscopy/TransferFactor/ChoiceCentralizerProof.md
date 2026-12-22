# The centralizer of `γ_T` for admissible choices: proof

Module `Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`.

`Langlands.Endoscopy.TransferFactor.choiceCentralizerLeTorus` proves
`ChoiceCentralizerLeTorusStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.ChoiceCentralizer`). Assume the data satisfy
`IsQuasiSplitTransferData`, `γ_G ∈ G(F)` is strongly regular (`IsStronglyRegularPoint F K γG`),
and `c` is a set of admissible choices for `(γ_H, γ_G)` (`IsQuasiSplitChoice … γH γG c`). Then
every `g ∈ G(K)` commuting with `γ_T = i(c.image)` lies in `i(T(K))`, where `i = c.inclusion`.

The fact comes from Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §3.1, where `T` is the centralizer of the strongly regular `γ`. The statement's page gives
its provenance. The Lean proof follows a different route from the descent argument sketched there.
It never descends a torus to `F`. It works over `K` with maximal tori of `G_K`, and uses that a
maximal torus stays maximal under base change.

## Implemented proof

**Points.** The `K`-points of `G_K` are identified with `G(K)` by `basePoints`. Three lemmas
compute through this identification.

- `basePoints_comp_baseChange`: for `f : H → G`, the base change `f_K` acts on `K`-points as `f`.
  It uses `basePoints_apply` (the definition of `basePoints`, by `rfl`) and
  `Lie.affineBaseChangeEquiv_target`.
- `basePoints_comp_innerIso`: the inner automorphism of `G_K` by a `K`-point `n` acts as
  conjugation by the corresponding element of `G(K)`. It uses `comp_innerIso_hom`.
- `basePoints_comp_baseChange_innerIso`: combining the two, `Int(x) ∘ f_K` acts as
  `q ↦ x f(q) x⁻¹`.

**Equality of tori over `K`.** Let `i : T → G` and `i'' : T'' → G` be maximal tori of a smooth
affine group `G` over `F`, let `K` be a separable closure of `F`, and let `x ∈ G(K)`. Assume
`i(T(K)) ⊆ x i''(T''(K)) x⁻¹`. Then `range_baseChange_eq_conj` shows that `i_K` and
`ι = Int(x) ∘ i''_K` cut out the same subgroup functor of `G_K`.

1. `i_K` and `i''_K` are maximal tori of `G_K` by `maximalTorusBaseChange` (Milne, *Algebraic
   Groups*, Theorem 17.82). `ι` is a closed subgroup by `IsClosedSubgroup.comp_iso`.
2. By `basePoints_comp_baseChange_innerIso` and the hypothesis, the `K`-points of `T_K` map into
   `ι`.
3. `T_K` is smooth, hence reduced (`isReduced_of_smooth_over_field`). Since `K` is separably
   closed, its `K`-points are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). So
   `SubgroupFunctor.range_le_of_dense_rationalPoints` gives `range i_K ≤ range ι`.
4. `ι` is a closed immersion and represents its range. So `i_K` factors as `f ≫ ι` with
   `f : T_K → T''_K` (`IsRepresentedBy.factorHom`, `factorHom_comp`). Maximality of `i_K` makes
   `f` an isomorphism. `SubgroupFunctor.range_iso_comp` gives the equality.

`mem_torusPoints_iff_conj` restates this on `K`-points: under the same hypotheses, `g ∈ i(T(K))`
holds exactly when `x⁻¹ g x ∈ i''(T''(K))`. So `i(T(K)) = x i''(T''(K)) x⁻¹`.

**Centralizer.** `centralizer_le_torusPoints_of_conj`: suppose the centralizer of `y ∈ G(K)` is
`i''(T''(K))` and `x y x⁻¹ = i(p)` with `p ∈ T(K)`. Then the centralizer of `i(p)` lies in
`i(T(K))`. Conjugation by `x⁻¹` maps the centralizer of `i(p)` into the centralizer of `y`, which
is `i''(T''(K))`. `T(K)` is commutative, so it centralizes `i(p)`, and therefore
`i(T(K)) ⊆ x i''(T''(K)) x⁻¹`. Then `mem_torusPoints_iff_conj` applies.

**The statement.** `choiceCentralizerLeTorus` takes the maximal torus `i''` and the centralizer
description of `γ_G` from `IsStronglyRegularPoint`. From the field `deltaIIIOne` of
`IsQuasiSplitChoice` (through `IsDeltaIIIOneValue`, `IsInvariantClass` and
`IsInvariantCocycle`) it takes `h ∈ G_sc(K)` whose image `x ∈ G(K)` satisfies `x γ_G x⁻¹ = γ_T`.
Smoothness of `G` comes from `hdata.reductive.smooth`. Then
`centralizer_le_torusPoints_of_conj` is applied with `i = c.inclusion`, `y = γ_G` and
`p = c.image`, both extended to `K`.

`lean_check` of `choiceCentralizerLeTorus` reports the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
