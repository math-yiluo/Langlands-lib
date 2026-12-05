# The geometric generic fibre comparison on the origin trait is Galois equivariant

Module `Langlands.Correspondence.Laumon.TraitGenericFibreAction`, namespace
`Langlands.Henniart.Laumon`. Everything in the module is proved.

## Main results

Let `k` be a field, `T` the origin trait `endTrait k FourierEnd.zero` with punctured trait `η`
and open immersion `j : η ⟶ T`, and let `Λ` be a commutative condensed coefficient ring. The
module `Langlands.Correspondence.Laumon.TraitSpecialization` defines, for a complex `D` on `η`,

- the comparison `traitGenericFibreComparison Λ D : RΓ(η̄, D) ⟶ (Ψ_id(Dj_! D))_x` from derived
  sections of `D` on the geometric generic fibre to the stalk, at the rational closed point
  `x = traitStrictClosedPoint`, of the identity-chart nearby cycles of the extension by zero;
- for `σ ∈ Gal(endGenericClosure k/endField k)`, the action `traitGenericFibreAction Λ D σ` on
  `RΓ(η̄, D)`, by pullback along the automorphism `traitNearbyGenericGalois` of the geometric
  generic fibre, which lies over `η`;
- and, in `Langlands.Correspondence.Laumon.NearbyCycles`, the action
  `rationalNearbyStalkAction Λ B x₀ hx₀ σ` on the stalk sections at the lift of a rational point
  `x₀` (here the closed point `endClosedPoint k`), built from the action
  `nearbyCyclesAction` of `σ` on the nearby cycles and the transport along the square
  `x ≫ s_σ = Spec τ_σ ≫ x` of the rational closed point.

The module proves:

- `traitGenericFibreAction_comp_comparison` (any field `k`): for every `D` and `σ`,
  `traitGenericFibreAction Λ D σ ≫ traitGenericFibreComparison Λ D =
  traitGenericFibreComparison Λ D ≫ rationalNearbyStalkAction Λ (Dj_! D) (endClosedPoint k) _ σ`.
- `traitGenericFibreComparisonIso` (finite `k`): the comparison as an isomorphism, by `asIso`
  from `isIso_traitGenericFibreComparison` (module
  `Langlands.Correspondence.Laumon.TraitGenericFibreComparisonIso`);
  `traitGenericFibreComparisonIso_hom` states that its underlying morphism is the comparison.
- `isTraitGenericFibreComparison` (finite `k`): `IsTraitGenericFibreComparison Λ D` holds for
  every complex `D` on `η`, that is, the comparison is invertible and Galois equivariant.

## Structure of the proof

Write `RΓ_G`, `RΓ_X`, `RΓ_F` for the derived direct images to `Spec ℤ` from the geometric generic
fibre `G`, the chart total space `X` and the point `F = Spec (strictResidueRing k)`, and `L_G`,
`L_X`, `L_F` for the corresponding derived pullbacks. Both actions are images under derived
coefficient sections of maps adjoint, for `L ⊣ RΓ`, to a composite
`(composition isomorphism) ≫ L_a(counit) ≫ θ`, where `L_a` is pullback along the automorphism and
`θ` a semilinear structure: on the generic side `θ` is the composition isomorphism for
`g_σ ≫ γ = γ`; on the stalk side it is the transport, which `arithmeticNearbyStalkTransport_eq`
writes as a pullback comparison followed by `Lx^*` of `nearbyCyclesAction`.

### Abstract diagram chase

The section `Abstract` works with arbitrary categories, adjunctions `LG ⊣ RG`, `LX ⊣ RX`,
`LF ⊣ RF`, `Lj ⊣ Rj`, `Lh ⊣ Rh`, functors and natural transformations standing for the pullbacks,
composition isomorphisms and pullback comparisons. Its main lemma `homEquivAction_comparison_aux`
proves the equivariance of `RG(U) ≫ (identification RG ≅ RX Rj) ≫ RX(unit of Lh ⊣ Rh) ≫
(identification RX Rh ≅ RF) ≫ RF(cxi)` in three steps, each by injectivity of the adjunction
bijection and naturality of counits:

1. a morphism `U` compatible with the semilinear structures commutes with the induced actions on
   direct images (`homEquivAction_comp_map_aux`);
2. the identification of direct images along `G ⟶ X ⟶ Spec ℤ` transports the action on the
   geometric generic fibre to the action on `RX(Rj P)` given by the base change of `θ` along the
   square `g_σ ≫ j = j ≫ c_σ` (`homEquivAction_pushforward_aux`), given a pasting identity of the
   composition isomorphisms;
3. the restriction to the point, adjoint to `κh ≫ Lh(counit) ≫ cxi`
   (`restriction_counit_aux`), intertwines that action with the stalk transport
   (`homEquivAction_restriction_aux`), given a second pasting identity.

`homEquivAction_comparison_aux₂`, `_aux₃` and `_aux₄` restate it with the nearby cycles written
as the composite `Lε ⋙ Rj ⋙ Li`, the pullback exchange given by its defining formula from the
pullback comparisons and the mate of the square on `j`, and the unit, the restriction, the
comparison and both actions given as variables with defining equations. All of these lemmas are
private.

### Coherence identities

The section `Coherence` proves, for arbitrary schemes, the identities used as hypotheses:

- `map_rightDerivedLowerStarComp_hom_counit`: the composition isomorphism of derived direct
  images followed by the counit of the composite is the composite of the counits (from Mathlib's
  `conjugateEquiv_counit` and `Adjunction.comp_counit_app`).
- `pullbackSquareComparison_hom_app_eq_of_eq`: the pullback comparison of a commutative square
  through any common value of its two composites (from
  `NearbyCyclesModel.pullbackSquareComparison_hom_app_eq_compOfEq` of weil-conjectures).
- `leftDerivedUpperStarCompOfEq_hom_app_comp_of_eq`,
  `leftDerivedUpperStarCompOfEq_hom_app_map_of_eq`: changing the intermediate factorization in
  transported composition isomorphisms.
- `compOfEq_unit_semilinear`: the unit map to the geometric generic fibre is semilinear for the
  automorphisms `g` of `G` and `c` of `X` with `ε ≫ c = g ≫ ε`.
- `compOfEq_generic_paste` and `compOfEq_point_paste`: the pasting identities of steps 2 and 3,
  for `g ≫ j = j ≫ c` and for the squares `x ≫ s = τ ≫ x`, `i ≫ c = s ≫ i`.

Each is reduced to a private diagram chase in arbitrary categories (`semilinear_aux`,
`paste_generic_aux`, `paste_point_aux`, `map_eqToHom_counit_aux`) whose inputs are associativity
of composition isomorphisms (`leftDerivedUpperStarCompOfEq_hom_app_assoc`,
`leftDerivedUpperStarCompOfEq_inv_app_assoc`) and inverse laws, so that no proof rewrites inside
derived-category terms. The private `_lb` variants take every isomorphism and adjunction of the
statement as an argument together with an equation to the construction.

### The concrete theorem

`traitGenericFibreAction_comp_comparison` collects as hypotheses the equation lemmas of
`traitGenericFibreAction`, `traitGenericFibreComparison`, `traitNearbySectionsRestriction`,
`rationalNearbyStalkAction`, `arithmeticNearbyStalkAction`, `traitGenericFibreUnit`,
`NearbyCyclesModel.Hom.pullbackExchange` and `nearbyCyclesAction`, the formula
`arithmeticNearbyStalkTransport_eq`, and the coherence identities at the origin trait
(`traitNearbyGenericGalois_geometricGenericPoint`, `strictChartGalois_projection`,
`rationalStrictChartPoint_galois`, the squares of `traitNearbyModelGalois`). It then uses the
tactics of `Langlands.Tactic.ApplyUnchecked`: after the hypotheses are reverted into the goal,
`canonicalize_proofs` replaces the closed proof arguments that it meets by one proof for each
expected type, `generalize_found` replaces thirty-two isomorphisms, adjunctions,
pullback exchanges and defined morphisms by variables, and `apply_unchecked` applies
`homEquivAction_comparison_aux₄` by syntactic matching. The kernel checks the resulting term, in
which the derived-category constructions occur only as arguments of the abstract lemma; the
theorem needs `maxHeartbeats 400000`.

## Origin

Fu, *A Thom–Sebastiani theorem in characteristic p* (2014), proof of Lemma 4.1 (printed
pp. 112–113), computes `RΓ(s̄, RΨ_η(K)) = RΓ(s̄, ī^* Rj̄_* j̄^*(K|S̃)) ≅ K_η̄` over the strict
henselization `S̃` of a henselian trait, and so regards `RΨ_η(K)` as the complex `K_η̄` with its
action of `Gal(η̄/η)`. The comparison of the Library is this identification for `K = Dj_! D` on
the origin trait, with condensed coefficients: the unit `D ⟶ Lj^* Dj_! D` pulled back to the
geometric generic fibre, followed by the restriction from sections over the identity chart to its
closed point. This module proves that it intertwines the two Galois actions, which the cited
proof uses implicitly; the proof is the naturality of every map involved under pullback along the
Galois automorphisms.
