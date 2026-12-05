# Laws of the stalk action induced by maps on a complex on the special fibre

The module `Langlands.Correspondence.Laumon.PointStalkGalois` proves the laws of
`pointStalkAction` and `rationalPointStalkAction` (module
`Langlands.Correspondence.Laumon.NearbyCycleContinuity`). These actions are formed on the stalk
coefficient complex of a complex `C` on the special fibre of a strict chart from given maps
`act σ : L(s_σ)^* C ⟶ C`. The module proves the composition and unit laws of a left action from
the corresponding laws of `act`. It also describes the action of an element of the inertia
group at the lift of a rational point. The laws are those that the module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk` proves for the nearby cycles, where
`act` is `nearbyCyclesAction`. The proofs here are the same, with `act` in place of the action
on the nearby cycles.

## Setting

`f : X ⟶ Spec A` is a chart and `ι : A →+* endStrictRing k`. `X^nr_s = strictChartSpecial ι f` is
the special fibre of the strict chart, `C` is a complex of module objects over the condensed
coefficient ring `Λ` on `X^nr_s`, and

`act σ hσ : L(s_σ)^* C ⟶ C`

is given for every `σ ∈ Gal(Ω_s/K)` preserving `ι`, where `s_σ = strictChartSpecialGalois f σ hσ`.
For a point `x : Spec F ⟶ X^nr_s` and a ring map `τ : F →+* F` with `x ≫ s_σ = T_τ ≫ x`, where
`T_τ = Spec.map (CommRingCat.ofHom τ)`, `pointStalkAction Λ f C act x σ hσ τ hx` is an
endomorphism of the stalk coefficient complex `RΓ(Spec ℤ, Rπ_* Lx^* C)`. For `f` over the end
ring `endRing k`, `ι = endStrictRingHom k` and a rational point `x₀` of the special fibre,
`rationalPointStalkAction Λ C act x₀ hx₀ σ` is this action at the lift
`x = rationalStrictChartPoint x₀ hx₀ : Spec (R^nr/(t)) ⟶ X^nr_s` with `τ = strictResidueGalois σ`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

At a point `x : Spec F ⟶ X^nr_s`:

- `pointStalkSemilinearTransport Λ C act x σ hσ τ hx`: the semilinear transport
  `L(T_τ)^* Lx^* C ≅ L(x ≫ s_σ)^* C ⟶ Lx^* C`, the composite of the composition isomorphisms of
  derived pullback, transport along `hx`, and `Lx^*(act σ hσ)`.
- `pointStalkAction_eq_transport`: `pointStalkAction` is the image under the derived coefficient
  sections `(condensedRingCoefficientSections Λ specZ).rightDerivedFunctor` of the adjoint, under
  `Lπ^* ⊣ Rπ_*` for `π = toSpecZ (Spec F)`, of the composite
  `Lπ^* Rπ_* Lx^* C ≅ L(T_τ)^* Lπ^* Rπ_* Lx^* C ⟶ L(T_τ)^* Lx^* C ⟶ Lx^* C` whose last map is
  `pointStalkSemilinearTransport`. This holds by definition.
- `pointStalkSemilinearTransport_eq`: the transport is the pullback comparison of the commutative square
  `x ≫ s_σ = T_τ ≫ x` at `C` followed by `Lx^*(act σ hσ)`.
- `pointStalkSemilinearTransport_mul`: the composition law of the transports for `σ * σ'` and
  `τ.comp τ'`, from the composition law of `act` in the form of `IsVanishingCyclesAction`, for
  proofs `e` of `T_τ ≫ T_τ' = T_{τ.comp τ'}` and `es` of `s_σ ≫ s_σ' = s_{σ * σ'}`.
- `pointStalkAction_mul`: **the composition law.** The action of `(σ * σ', τ.comp τ')` is the
  action of `(σ', τ')` followed by that of `(σ, τ)`, when
  `act (σ * σ') = c_es ≫ L(s_σ)^*(act σ') ≫ act σ` with `c_es` the composition isomorphism
  `leftDerivedUpperStarCompOfEq Λ es`.
- `pointStalkAction_eq_id_of_eq`: **the unit law.** For `σ = 1`, a ring map `τ` equal to
  `RingHom.id F` and a proof `e1` of `s_1 = 𝟙`, the action is the identity when `act 1` is the
  transport along `e1` followed by the identity isomorphism `leftDerivedUpperStarId : L(𝟙)^* ≅ 𝟭`.
- `pointStalkAction_eq_of_eq_id`: if `τ = RingHom.id F` and `s_σ = 𝟙`, the action of `σ` is the
  image under `RΓ ∘ Rπ_* ∘ Lx^*` of the endomorphism
  `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` whose last map is `act σ hσ`.

At the lift of a rational point, for `f : X ⟶ Spec (endRing k)` and `ι = endStrictRingHom k`:

- `rationalPointStalkAction_one` and `rationalPointStalkAction_mul`: the unit and composition laws
  of a left action of the whole group `Gal(Ω_s/K)`, under the unit and composition laws of `act`
  stated as in the second and third conjuncts of `IsVanishingCyclesAction`.
- `rationalPointStalkAction_eq_of_mem_inertia`: for `σ` in the inertia group
  `(endUnramifiedField k).fixingSubgroup` and a proof of `s_σ = 𝟙`, the action of `σ` is the image
  under `RΓ ∘ Rπ_* ∘ Lx^*` of the endomorphism `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C` given by `act σ`.
- `homology_rationalPointStalkAction_one`, `homology_rationalPointStalkAction_mul` and
  `homology_rationalPointStalkAction_eq_of_mem_inertia`: the same statements for the maps induced
  on the `n`-th cohomology `DerivedCategory.homologyFunctor _ n`; the last one is written with
  `pointSectionsCohomologyMap` of the module `Langlands.Correspondence.Laumon.FiniteStalkSections`.

## Proofs

**Transport.** `pointStalkSemilinearTransport_eq` unfolds the transport and rewrites with
`pullbackSquareComparison_hom_app` (weil-conjectures), which writes the pullback comparison of a
square as the composite of the two composition isomorphisms with transport along the square.

**Composition law.** `pointStalkSemilinearTransport_mul` applies `transport_comp_aux` (module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk`) to the three pullback comparisons of
the squares for `σ`, `σ'` and `σ * σ'`. Its inputs are `pointStalkSemilinearTransport_eq` for the three
transports, the pasting law `pullbackSquareComparison_hom_app_paste_of_eq` (weil-conjectures) and
the composition law of `act`. `pointStalkAction_mul` applies `stalkAction_comp_aux` of the same
module to `pointStalkSemilinearTransport_mul`, with `e = specMap_ofHom_comp_ofHom τ τ'` and the
associativity `leftDerivedUpperStarCompOfEq_hom_app_assoc'` for `T_τ`, `T_τ'` and `toSpecZ`. The
three objects and maps that these lemmas take as separate arguments are the canonical ones, by
`rfl` and `HEq.rfl`.

**Unit law.** By `pointStalkSemilinearTransport_eq` and `pullbackSquareComparison_hom_app_comp_map_of_eq_id`
(module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence`), the transport for `σ = 1`
is the identity isomorphism after an `eqToHom`, since `T_τ = 𝟙` (`specMap_ofHom_eq_id_of_eq`) and
`act 1` has the given form. `map_homEquiv_eq_id_of_eq_id_of_heq` (module
`Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk`) then shows that the action is the
identity.

**Trivial action on the special fibre.** The proof of `pointStalkAction_eq_of_eq_id` writes
`act σ` as transport along `s_σ = 𝟙`, then the identity isomorphism `L(𝟙)^* C ≅ C`, then the
endomorphism `ψ = (L(𝟙)^* C ≅ C)⁻¹ ≫ eqToHom ≫ act σ`. The lemma
`pullbackSquareComparison_hom_app_comp_map_of_eq_id_comp` (module
`Langlands.Correspondence.Laumon.NearbyStalkInertia`) shows that the transport is the identity
isomorphism followed by `Lx^* ψ`. The lemma `homEquiv_comp_eq_map_of_eq_id` of the same module
shows that the adjoint is `Rπ_*(Lx^* ψ)`. The derived coefficient sections are applied to both
sides with `congrArg`.

**Rational points.** At the lift of a rational point, `σ` preserves `ι`
(`strictRingGalois_comp_endStrictRingHom`) and acts on the point through `strictResidueGalois σ`
(`rationalStrictChartPoint_galois`). That map is the identity for `σ = 1`
(`strictResidueGalois_one`), is multiplicative (`strictResidueGalois_mul`), and is the identity
exactly for `σ` in the inertia group (`mem_fixingSubgroup_iff_strictResidueGalois_eq_id`). The
three statements on the stalk complex specialize `pointStalkAction_eq_id_of_eq`,
`pointStalkAction_mul` and `pointStalkAction_eq_of_eq_id`. For the composition law the ring map
`strictResidueGalois (σ * σ')` is rewritten to `(strictResidueGalois σ).comp (strictResidueGalois σ')`,
in the hypothesis on the point and, by `congr`, in the action. The statements on `Hⁿ` follow by
`congrArg` and the functoriality of `DerivedCategory.homologyFunctor _ n`.

## External declarations

The weil-conjectures commit is `a25955cde4f85f67bef3149a6efc3efe20c22132`. With module names given
without their prefix `WeilConjectures`, the module uses from it, in the namespace
`AlgebraicGeometry.ProEtale.CondensedRing`, `leftDerivedUpperStarComp` and
`derivedUpperStarLowerStarAdjunction` (`SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`),
`leftDerivedUpperStarId` (`SixFunctors.ProEtale.ModuleObject.Derived.UpperStarCoherence`),
`leftDerivedUpperStarCompOfEq` and `pullbackSquareComparison_hom_app_paste_of_eq`
(`SixFunctors.NearbyCycles.HomComp`), `condensedRingCoefficientSections`
(`SixFunctors.ProEtale.ModuleObject.Derived.CondensedOrdinaryCompactCohomology`),
`pullbackSquareComparison` (`SixFunctors.ProEtale.ModuleObject.Derived.Localizing`) and
`pullbackSquareComparison_hom_app`
(`SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence`); and, in the namespace
`AlgebraicGeometry.ProEtale`, `toSpecZ`, `comp_toSpecZ` and `specZ`
(`SixFunctors.ProEtale.ModuleObject.Basic`). `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for every declaration of this module.

The instance `commShift_leftDerivedUpperStarCompOfEq_hom` gives compatibility with shifts for the composition isomorphism of derived pullbacks along a specified factorization.
