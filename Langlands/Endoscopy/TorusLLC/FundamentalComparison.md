# From cocharacter coordinates to fundamental-group coordinates

The Library has two interfaces for the characters of tori attached to Weil cocycles:

- `Langlands.Endoscopy.Cover.IsOrdinaryTorusLLC`, for one torus, on cocycles valued in
  `T̂ = Hom(X_*(T_{F̄}), ℂˣ)` (cocharacter coordinates) and characters of the affine
  points `Cover.TorusPoints F T`;
- `Langlands.Endoscopy.MW.TorusLaw`, for all tori at once, on the central parameters
  `MW.CentralParameters` valued in `Hom(π₁(T), ℂˣ)` (fundamental-group coordinates) and
  homomorphisms on `GroupScheme.rationalPoints`, continuous for the rational-point
  topology, constant on `MW.SameParameter` classes and natural for `MW.pullParameter`.

This module transports a family in the first form, as in
`Langlands.Endoscopy.TorusLLC.Basic`, to the second. Here `F : Type` is a
characteristic-zero field, `F̄ = AlgebraicClosure F`, and `ρ : W →ₜ* Gal(F̄/F)` is
arbitrary. Declarations are in `Langlands.Endoscopy.TorusLLC`.

## The two comparisons

- **Parameters.** `cocharacterCocycle ρ T hT` is `MW.cocyclePull` along
  `LocalDuality.torusToFundamental F F̄ T hT : X_*(T_{F̄}) → π₁(T)`, the equivariant
  quotient-and-comparison map, which `LocalDuality.torusFundamental` proves bijective. A
  central parameter `a` goes to the cocycle `w ↦ a(w) ∘ torusToFundamental`
  (`cocharacterCocycle_apply`).
- **Points.** `rationalPointsMulEquiv T : rationalPoints T.toGrp ≃* TorusPoints F T` is
  the identification `PointTopology.rationalPointEquiv` of the two test objects, which is
  precomposition with an isomorphism and hence multiplicative (`MonObj.comp_mul`). It is
  the underlying map of `GroupScheme.rationalPointsAffineHomeomorph`, a homeomorphism for
  the rational-point and regular-function topologies.

## Naturality of the comparisons

For tori `T, U` and a homomorphism `g : T.toGrp ⟶ U.toGrp` (written
`Additive.ofMul g : T ⟶ U` as a morphism of commutative group schemes):

- `inducedMap_torusToFundamental`: `π₁(g) ∘ torusToFundamental_T =
  torusToFundamental_U ∘ g_*` on cocharacters, with `g_* = Cover.torusLatticeHom`. This is
  the factorization law of `LocalDuality.torusFundamental`, applied to the presentation
  `LocalDuality.wholeTorusChoice` of `U`, whose maximal torus is `U` itself with identity
  inclusion.
- `cocharacterCocycle_pullParameter`: the cocharacter coordinates of
  `MW.pullParameter ρ _ _ g a` are the pullback along `g_*` (`Cover.analyticPull`) of
  those of `a`.
- `rationalPointsMulEquiv_map`: the point identification carries
  `rationalPoints.map g` to `pointsHom (Additive.ofMul g)`, by associativity of
  composition.

## The torus law

Assume a topology on `F`. For `L : Correspondence ρ`, `transportedAssign ρ L T hT a` is
the homomorphism `x ↦ L_T(cocharacterCocycle a)(rationalPointsMulEquiv x)`.

`toTorusLaw ρ L hL`, for `hL : IsNaturalCorrespondence ρ L`, is the `MW.TorusLaw ρ` with
this assignment. Its three conditions are proved as follows.

- *Continuity* (`MW.PointContinuous`): `L_T(…)` is continuous on `TorusPoints F T`, and
  `rationalPointsAffineHomeomorph` is continuous from the rational-point topology, with
  the affineness instance used by `PointContinuous`.
- *Classes*: if `b = z · a · (ρ(·) • z⁻¹)` (`MW.SameParameter`), pulling back along
  `torusToFundamental` gives the same relation for the cocharacter coordinates, with
  `Cover.analyticPull_smul` for the action; the fibre clause of
  `Cover.IsOrdinaryTorusLLC` then gives equal characters.
- *Naturality*: `cocharacterCocycle_pullParameter` and `rationalPointsMulEquiv_map` reduce
  `MW.TorusLaw.natural` to `Cover.IsNaturalTorusLLC` for `Additive.ofMul g`.

`toTorusLaw_assign` records that the law agrees with `L` under the two canonical
comparisons, by definition.

## Provenance

This is an internal comparison between two Library interfaces; it asserts nothing about
the existence of a correspondence. The coordinate change is the identification of the
dual torus `Hom(X_*(T), ℂˣ)` with `Hom(π₁(T), ℂˣ)` for a torus, where the coroot
lattice is zero (`MW.WeilPullback`, `LocalDuality.FundamentalClasses`).
