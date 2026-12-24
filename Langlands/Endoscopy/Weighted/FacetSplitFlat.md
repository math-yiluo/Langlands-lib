# The fixed apartment as the real cocharacters of the special torus

This module identifies the fixed apartment `t.flat e ∅` of a realized transport with the real
cocharacter space of a special maximal split torus of a tame chart. The identification holds
under one hypothesis: every integral pairing invariant under the transport weights must be the
weight of a cocharacter in the chart apartment. The module proves the linear isomorphism and
its compatibility with characters, which are the `emb` and `pairing` fields of
`Inherited.SplitApartment` (module `FacetSplitApartment`). The mathematics is the standard
description of the apartment of a maximal split torus (Borel–Tits, *Groupes réductifs*,
Publ. Math. IHÉS 27 (1965), §§4–5; Borel, *Linear algebraic groups*, 2nd ed., §§20–21): the
real cocharacters of a maximal `F`-split torus are the Galois-invariant real cocharacters of a
maximal torus containing it. Here this is written in the coordinates of the Library's tame
charts.

## Real directions of a torus

- `realDirectionHom` is `realDirection` (module `FacetChartDirection`) as an additive map from
  integral pairings `D.X →ₗ[ℤ] ℤ` to `RealCocharacters D = D.XQ →ₗ[ℚ] ℝ`.
- For a commutative group scheme `T` over a field and `φ : D.X →ₗ[ℤ] characterLattice T`,
  `latticeCopairing T φ ν` is the pairing `χ ↦ ⟨φ χ, ν⟩` of a cocharacter `ν`. The map
  `latticeDirection T φ : RealTorusSpace.V T →ₗ[ℝ] RealCocharacters D` is the real scalar
  extension of `ν ↦ realDirection (latticeCopairing T φ ν)`.
- `latticeDirection_ratMap`: the value of `latticeDirection T φ v` on the rationalization of
  `χ` is `RealTorusSpace.eval T (φ χ) v`. The proof is by induction on the tensor `v`.
- `latticeDirection_injective`: if `T` is split and `φ` is surjective, the map is injective.
  A vector in the kernel is killed by every integral character, so it is zero by
  `BruhatTits.Cartan.eq_zero_of_eval_eq_zero`.

## Averaging

- `realCocharacters_ext`: a real cocharacter is determined by its values on the rationalized
  characters `ratMap D.X χ`.
- `mem_span_realDirection_of_invariant`: let `H` be a finite subgroup of `D.X ≃ₗ[ℤ] D.X`. If a
  real cocharacter `z` satisfies `z (h χ) = z χ` on rationalized characters for every `h ∈ H`,
  then `z` lies in the real span of the `realDirection w` for the integral pairings `w` that are
  invariant under `H`. The proof chooses a `ℤ`-basis `b` of `D.X` and sets
  `w_i = ∑_{h ∈ H} b.coord i ∘ h`. These pairings are invariant because left translation
  permutes `H`. Evaluating at `χ`, and expanding `h χ` in the basis, gives
  `|H| • z = ∑_i z (b_i) • realDirection w_i`.

## The special torus

Fix a tame chart `C` and a maximal split torus `a : T ⟶ C.G` over `F` whose geometric points
lie in the embedded chart torus. These are the first two clauses of `Chart.Special`, the
section hypotheses `ha` and `hs`. The module `FacetSplitTorusFactor` gives the factorization
`Chart.torusFactor` of the base-changed torus through the chart torus. It also gives the
restriction `Chart.restrict ha hs : D.X →ₗ[ℤ] characterLattice T`.

- `Chart.direction ha hs` is `latticeDirection T (C.restrict ha hs)`. By `direction_ratMap`, its
  value on `ratMap D.X χ` is the evaluation of `restrict χ`.
- `Chart.direction_mem_flat`: for a transport `t` realized by `C` and any frame
  `e : V ≃ₗ[ℝ] RealCocharacters D`, `e.symm (direction v)` lies in `t.flat e ∅`. On a pure
  tensor `s ⊗ ν`, the vector is `s • realDirection` of the apartment pairing of
  `groupHom ν ≫ a`, which is in the apartment by `Chart.inApartment_restrict`. It lies in the
  fixed flat by `Chart.InApartment.symm_realDirection_mem_flat`. The general case follows by
  linearity.
- `Chart.direction_eq_comp`: `direction` is the composite of three maps. The first is the real
  extension of `cocharacterLattice.baseChange` to the separable closure. The second is
  `RealTorusSpace.cocharacterMapReal` of `torusFactor`. The third is `latticeDirection` of the
  chart torus with the chart weights `C.L.weight`. The identity on pure tensors is
  `latticePairing_cocharacterMapInt_left`, then `Chart.baseChange_restrict`, then
  `latticePairing_baseChange`.
- `Chart.direction_injective`: each factor of this composite is injective.
  - The base change of cocharacters of the split torus `T` is bijective, and tensoring with `ℝ`
    over `ℤ` preserves injectivity.
  - The factorization is a monomorphism, since its composite with the chart torus is the base
    change of the closed immersion `a`. So `cocharacterMapReal_injective` applies.
  - The chart torus is split and `C.L.weight` is a bijection, so `latticeDirection_injective`
    applies.

## Descent of apartment cocharacters

- `commute_comp_hom`: values of a homomorphism out of a commutative group scheme commute.
- `Chart.InApartment.weight_unique`: a cocharacter in the chart apartment has unique weights. Both
  weights are the pairings of the chart characters with `InApartment.torusCocharacter`
  (`InApartment.latticePairing_torusCocharacter`, module `FacetApartmentSigns`), and this
  cocharacter depends only on the cocharacter `ψ`.
- `Chart.InApartment.commute_special`: a cocharacter `ψ` over `F` in the chart apartment commutes
  with `a` on all points. Base change to the separable closure is faithful
  (`GaloisCocharacterDescent.faithful_algebraPullback`) and compatible with products. After base
  change, `ψ` factors through the chart torus (`InApartment.baseChangeCocharacter_eq`), and so
  does `a` (`Chart.torusFactorHom_comp`). Values in the commutative chart torus commute.
- `Chart.InApartment.exists_cocharacter`: the weights `w` of such a `ψ` are
  `latticeCopairing T (C.restrict ha hs) ν` for a cocharacter `ν` of `T`. By the commutation and
  `IsMaximalSplitTorus.exists_factor_of_commute`, `ψ = groupHom ν ≫ a` for some `ν`. Then
  `Chart.inApartment_restrict` and `weight_unique` identify the weights.

## The fixed apartment

Let `t` be a transport realized by `C` (`ht : C.Realizes t`) and `e` a frame.

- `Chart.flatDirection` is `e.symm ∘ direction` with values in `t.flat e ∅`. It is injective
  (`flatDirection_injective`).
- `Chart.exists_direction_eq`: the hypothesis `hex` says that every integral pairing `w` with
  `w (t.weight τ χ) = w χ` for all `τ` and `χ` is the weight of some cocharacter `ψ` over `F` in
  the chart apartment. Under `hex`, every `ℓ ∈ t.flat e ∅` has `e ℓ = direction v` for some
  `v`. The transport weights form a finite subgroup `H` of `D.X ≃ₗ[ℤ] D.X` with range equal to
  `Set.range t.weight` (`weightImageStatement`). The vector `e ℓ` is invariant under `H` by the
  definition of the fixed flat. So averaging puts `e ℓ` in the span of the `realDirection w`
  for `H`-invariant integral `w`. Each such `w` comes from a cocharacter in the apartment by
  `hex`, hence from a cocharacter `ν` of `T` by `exists_cocharacter`. Then
  `realDirection w = direction (1 ⊗ ν)`.
- `Chart.flatEquiv ha hs ht e hex : RealTorusSpace.V T ≃ₗ[ℝ] t.flat e ∅` is `flatDirection`,
  which is bijective under `hex`.
- `Chart.flatEquiv_pairing`: `e (flatEquiv v) (ratMap D.X χ) = RealTorusSpace.eval T (restrict χ) v`.
  This is the `pairing` field of `Inherited.SplitApartment`.

The module does not prove `hex`, and it does not prove the `isometry` field of
`Inherited.SplitApartment`.
