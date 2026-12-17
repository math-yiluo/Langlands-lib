# Torus tests characterize the local invariant

The module `Langlands.Endoscopy.LocalDuality.CocenterInvariantProof` proves

```lean
theorem cocenterInvariant : CocenterInvariantStatement.{u}
```

`CocenterInvariantStatement` (in `Langlands.Endoscopy.LocalDuality.CocenterInvariant`)
assumes `TorusDualityStatement`, `TorusFundamentalStatement`, `CocenterClassesStatement`,
`LocalCocycleComparisonStatement` and `CocenterH1Statement`. Under these hypotheses, let
`H` be a connected reductive group over a nonarchimedean local field `F` whose derived
subgroup is simply connected, with `K` a separable closure of `F`. Then:

* every class `x : SchemeH1 F K H` has exactly one `a : ReductiveClasses F K H hH` with
  `HasCocenterInvariant F K H hH x a`, that is, for every torus `T`, every morphism
  `q : H ⟶ T` and every class map `d` of `T` satisfying `IsTorusClassMap`,
  `reductiveClassesMap q a = torusToReductive T (d (schemeH1Map q x))`;
* two classes with the same invariant are equal.

The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Mathematical origin

This is the first stage of Kottwitz's construction of the local invariant
(R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
proof of Theorem 1.2, pp. 368–369). For `G` with simply connected derived group and
`D = G/G_der`, the invariant of `G` must be the composite
`H¹(F, G) → H¹(F, D) → A(D) = A(G)`, because it is functorial for `G → D`. Here the
invariant takes values in the torsion coinvariants of the algebraic fundamental group,
and functoriality is expressed by tests against all morphisms to tori.

## Structure of the Lean proof

### Algebraic helpers

* `eq_of_forall_character_eq`: in a finite commutative group, two elements on which
  every homomorphism to `ℂˣ` agrees are equal. This is
  `CommGroup.forall_apply_eq_apply_iff` from Mathlib, applied with the exponent of the
  group, which is nonzero in `ℂ`.
* `intertwiningInverse` and `coinvariantsMap_injective`: the inverse of a bijective
  intertwining map is intertwining. So a bijective intertwining map induces a map on
  coinvariants that has a left inverse, hence is injective.

### Functoriality

* `reductiveClassesMap_comp`: `reductiveClassesMap (f ≫ g) = reductiveClassesMap g ∘
  reductiveClassesMap f`. This is checked on representatives of coinvariants, using the
  composition law of `algebraicFundamentalGroupFunctor`.
* `schemeH1Map_comp_groupHom`: the map on first cohomology of a composite
  `q ≫ groupHom g`, with `g` a morphism of commutative group schemes, is `torusH1Map g`
  after `schemeH1Map q`. Both sides are induced by postcomposing cocycles.

### Factorization through the cocenter

`exists_factor_cocenterQuotient`: let `q : H ⟶ T₀` be an fppf quotient of `H` by the
range of an inclusion of the derived subgroup, with `T₀` a torus. Then every morphism
`q' : H ⟶ T` to a torus has the form `q ≫ groupHom g` for some `g : T₀ ⟶ T`. The kernel
inclusion of `q` exhibits the derived subgroup (`IsDerivedSubgroup`). So `q'` kills it by
`IsDerivedSubgroup.comp_eq_one`, as `T` is commutative and separated, and `g` is
`FpqcHomDescent.hom`. The flatness, surjectivity and affineness instances that this
needs come from the fppf quotient and from `IsConnectedReductive`.

### Torus duality

* `torsionRestriction_surjective_of_duality`: suppose `d` is a class map of a torus `T`
  (`IsTorusClassMap`) and `e` is a duality isomorphism (`IsTorusDuality`). Then every
  character `χ` of `TorusClasses F K T` is `torsionRestriction κ` for some fixed dual
  point `κ`. Take `κ` to be a representative of the component `e⁻¹(χ ∘ d)`. Both
  defining properties compute `torsionRestriction κ (d y)` and `e (component κ) y` by the
  same `HasTorusValue`, so the two are equal.
* `torusClass_naturality`: for a morphism of tori `f : T ⟶ U` and class maps `dT`, `dU`,
  we have `reductiveClassesMap (groupHom f) (torusToReductive T (dT y)) =
  torusToReductive U (dU (torusH1Map f y))`. Since `torusToReductive U` is bijective
  (`TorusFundamentalStatement`), write the left side as `torusToReductive U w`. It
  suffices to show `dU (torusH1Map f y) = w`, and by `eq_of_forall_character_eq` it is
  enough to compare the values of `torsionRestriction κU` for all fixed dual points
  `κU` of `U`.
  * On the left: by `TorusNaturalityAt` there is a `κ` that is the dual pullback of `κU`
    (`IsDualPullback`) and whose component is the image of the component of `κU`. The
    duality isomorphisms turn the value into `torsionRestriction κ (dT y)`. That is
    `κ(ν) = κU(ν ≫ f)` for a cocharacter `ν` representing `dT y`.
  * On the right: the value is `κU(m)` for a cocharacter `m` representing `w`. The
    factorization law of `TorusFundamentalStatement`, applied with the whole torus `U`
    as maximal torus (`wholeTorusChoice`), shows that `torusToFundamental U` sends `m`
    and `ν ≫ f` to the same coinvariant class. This map is bijective, so by
    `coinvariantsMap_injective` the classes of `m` and `ν ≫ f` agree.

### The main theorem

Write `HasSimplyConnectedDerivedGroup H` as an inclusion `D ⟶ H` of a simply connected
derived subgroup. `cocenterQuotientExistence` gives an fppf quotient `q : H ⟶ T₀` by the
derived subgroup with `T₀` a torus. `CocenterClassesStatement` makes
`reductiveClassesMap q` bijective. `CocenterH1Statement` makes `schemeH1Map q` injective.
Let `d₀` be the class map of `T₀` given by `TorusDualityStatement`.

* **Reduction to `q`.** Suppose `reductiveClassesMap q a = torusToReductive T₀ (d₀
  (schemeH1Map q x))`. Then `HasCocenterInvariant x a` holds. Indeed, a test morphism
  `q'` to a torus `T` with class map `d` factors as `q ≫ groupHom g`
  (`exists_factor_cocenterQuotient`). Then `reductiveClassesMap_comp`,
  `torusClass_naturality` and `schemeH1Map_comp_groupHom` turn the test for `q'` into
  the image under `g` of the test for `q`.
* **Existence.** Take `a` to be the preimage under the bijection `reductiveClassesMap q`
  of `torusToReductive T₀ (d₀ (schemeH1Map q x))`.
* **Uniqueness.** Any invariant `b` satisfies the test for `(T₀, q, d₀)`. So
  `reductiveClassesMap q b = reductiveClassesMap q a`, and `b = a` by injectivity.
* **Separation.** If `x` and `y` share the invariant `a`, the test for `(T₀, q, d₀)` gives
  `torusToReductive T₀ (d₀ (schemeH1Map q x)) = torusToReductive T₀ (d₀ (schemeH1Map q
  y))`. Then `x = y` follows from the injectivity of `torusToReductive T₀`, `d₀` and
  `schemeH1Map q`.
