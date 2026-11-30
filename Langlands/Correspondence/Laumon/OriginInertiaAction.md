# The inertia of an end acts trivially on covers coming from the affine line

Katz (1986), Lemma (1.3.2), pp. 74–75, contains the implication 4) ⇒ 1), called obvious there:
a covering of `𝔾_m` whose inverse image under an `N`-th power map, `N` prime to `p`, extends to
a finite étale covering of the affine line with `p`-group geometric monodromy is special, in
particular tame at zero. The reason for tameness is that the inverse image is unramified at zero
and the `N`-th power map is tamely ramified. The module
`Langlands.Correspondence.Laumon.OriginInertiaAction` proves the corresponding statement for
composite covers in the Library's setting, where tameness at an end is a condition on the action
of the wild inertia of the henselian end field. The proof is derived.

Notation: `k` is a finite field, `K = endField k`, `Ω = endGenericClosure k` its separable
closure, `Ω̄ = AlgebraicClosure Ω`, `ι = endClosureInclusion k : Ω →+* Ω̄`, `t` the image in `Ω` of
the uniformizer `endUniformizer k .zero`, `v = endClosureValuation k`
(`Langlands.Correspondence.Laumon.EndInertiaBridge`); `k'` is a field with an algebra structure
over `k`, `n : ℕ`, `e` an end, `q = kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k`
(`Langlands.Correspondence.Laumon.KummerConstantMap`),
`jG = gmToSpecPolynomial k' : gmOpen k' ⟶ Spec k'[X]`
(`Langlands.Correspondence.Laumon.ExtendOverOrigin`), and `pushforwardCover q Z` is the composite
cover of `Langlands.Correspondence.Laumon.PushforwardCover`.

## Statements

- `comp_left_eq_of_specMap_comp`: let `Y` be a scheme, `ψ : Ω₁ →+* Ω₂` a homomorphism of
  separably closed fields in `Type u`, `s : Spec Ω₁ ⟶ Y`, `s' = Spec ψ ≫ s`, and `f`, `f'`
  endomorphisms of `Spec Ω₁`, `Spec Ω₂` with `f' ≫ Spec ψ = Spec ψ ≫ f`. If `f ≫ x₀ = x₀` for the
  underlying morphism `x₀` of every point of the fibre of a finite étale cover `P` at `s`, then
  `f' ≫ x = x` for the underlying morphism `x` of every point of its fibre at `s'`.
- `zpow_natCast_eq_of_zpow_neg_mul_eq`: in a group, if `ε : ℤ` satisfies `ε * ε = 1` and
  `u ^ (-ε * n) = w ^ (-ε)` for `n : ℕ`, then `u ^ n = w`.
- `specMap_comp_left_eq_of_valuation_inertia`: let `k'` be a field, `Ω'` a separably closed
  field in the same universe with a valuation `v'` with values in `ℝ≥0`, `c : k' →+* Ω'` with
  `v' (c a) = 1` for `a ≠ 0`, and `ϖ ≠ 0` in `Ω'` with `v' ϖ < 1`; let `φ : k'[X] →+* Ω'` be the
  evaluation at `ϖ` over `c`, and assume that every element of `Ω'` is a root of a polynomial
  over `k'[X]` whose image under `φ` is separable. Let `σ` be a ring automorphism of `Ω'` with
  `σ ∘ φ = φ` and `v' (σ b - b) < 1` for every `b` integral over the image of `φ`. Then for
  every finite étale cover `P` of `Spec k'[X]` and every point `w` of its fibre at `Spec φ`,
  `Spec σ ≫ w = w` on underlying morphisms.
- `valuation_le_one_of_isIntegralElem`: with `v'`, `c`, `ϖ` as above but only `v' ϖ ≤ 1`, an
  element of `Ω'` integral over the image of `φ` has valuation at most `1`.
- `endClosureValuation_sub_lt_one_of_mem_fixingSubgroup`: for `τ` in
  `(endUnramifiedField k).fixingSubgroup` and `b : Ω` with `v b ≤ 1`, `v (τ b - b) < 1`.
- `endGaloisSpec_comp_specMap_endClosureInclusion` (`k` any field): for `τ` in `Gal(Ω/K)`,
  `endGaloisSpec k τ ≫ Spec ι = Spec ι ≫ Spec τ`, where `endGaloisSpec k τ` is `Spec` of the
  extension of `τ` to `Ω̄` (`Langlands.Correspondence.Laumon.TameCoverFibres`).
- `gmEndPoint_eq_specMap_endClosureInclusion_comp` (`k` any field): for an end `e₀`,
  `gmEndPoint k e₀ = Spec ι ≫ Spec (algebraMap K Ω) ≫ puncturedEndToGm k e₀`.
- `specMap_comp_left_eq_of_mem_fixingSubgroup`: let `k'` be finite over `k`, `c : k' →+* Ω`
  restricting to the constants on `k`, and `ϖ` a unit of `Ω` with `ϖ ^ n = t`; let `φ` be the
  evaluation at `ϖ` over `c`. If `τ` in `(endUnramifiedField k).fixingSubgroup` satisfies
  `τ ∘ φ = φ`, then `Spec τ ≫ w = w` for the underlying morphism `w` of every point of the fibre
  at `Spec φ` of every finite étale cover of `Spec k'[X]`.
- `specMap_comp_left_eq_of_mem_endWildInertia`: let `k'` be finite and separable over `k` and
  `(n : k') ≠ 0`. Let `Ē` be a finite étale cover of `Spec k'[X]` and `τ ∈ endWildInertia k`.
  Then `Spec τ ≫ x₀ = x₀` for the underlying morphism `x₀` of every point of the fibre of
  `pushforwardCover q (jG^* Ē)` at `Spec (algebraMap K Ω) ≫ puncturedEndToGm k e.opposite`.
- `isTameCoverAt_opposite_pushforwardCover`: under the same hypotheses on `k'` and `n`, for
  every finite étale cover `Ē` of `Spec k'[X]`, the cover `pushforwardCover q (jG^* Ē)` of
  `gmOpen k` is tame at `e.opposite` (`IsTameCoverAt k e.opposite`).

## Proofs

- `comp_left_eq_of_specMap_comp`: a point `x` of the fibre at `Spec ψ ≫ s` is `Spec ψ ≫ x₀` for a
  point `x₀` of the fibre at `s` (`existsUnique_specMap_comp_left`,
  `Langlands.Correspondence.Laumon.FiberAutomorphismTransport`), and
  `f' ≫ Spec ψ ≫ x₀ = Spec ψ ≫ f ≫ x₀ = Spec ψ ≫ x₀`.
- `specMap_comp_left_eq_of_valuation_inertia`: `φ` is injective
  (`eval₂RingHom_injective_of_valuation`), so `Ω'` is an algebra over the fraction field `F` of
  `k'[X]`, separable by hypothesis, hence Galois, `Ω'` being separably closed. The elements of
  valuation less than `1` in the integral closure of `k'[X]` in `Ω'` form a maximal ideal `Q`
  (`valuationIdeal_isMaximal`, `Langlands.Correspondence.Laumon.PolynomialValuationInertia`,
  transported from the integral closure of the image of `φ`). The automorphism `σ` fixes the
  image of `F` and lies in the inertia group of `Q`, so weil-conjectures's
  `galoisToAut_hom_app_eq_of_mem_inertia`, applied to the identity of `Spec k'[X]`, shows that it
  acts trivially on the fibres at `Spec Ω' → Spec F → Spec k'[X]`, which is `Spec φ`.
- `endClosureValuation_sub_lt_one_of_mem_fixingSubgroup`: `τ` is the restriction of an
  automorphism `σ` of the separable closure of `k((t))` (`henselianCompletionGalois`,
  `Langlands.Correspondence.Laumon.CompletionGaloisProof`), which lies in the Library's absolute
  inertia because `τ` fixes the constants (`mem_absoluteInertia_iff`,
  `mem_fixingSubgroup_endUnramifiedField_iff`); conclude by
  `sub_lt_one_of_mem_absoluteInertia`, the valuation `v` being the restriction of the Library's
  `closureValuation`.
- `endGaloisSpec_comp_specMap_endClosureInclusion`: by `fieldGaloisLift_algebraMap`.
  `gmEndPoint_eq_specMap_endClosureInclusion_comp`: by
  `specAlgebraMap_comp_specAlgebraMap_eq_fieldGeometricPoint`.
- `specMap_comp_left_eq_of_mem_fixingSubgroup`: the hypotheses of
  `specMap_comp_left_eq_of_valuation_inertia` hold for `v`: the nonzero values of `c` have
  valuation `1` (`valuation_eq_one_of_isAlgebraic`), `v ϖ < 1` (`valuation_lt_one_of_pow_eq`),
  separability holds (`exists_separable_map_eval₂RingHom`), and `τ` moves integral elements,
  which have valuation at most `1`, by elements of valuation less than `1`.
- `specMap_comp_left_eq_of_mem_endWildInertia`: the underlying morphism of `x₀` is a morphism
  `w₀` from `Spec Ω` to the fibre product of `Ē` and `gmOpen k'` over `Spec k'[X]`. Its second
  component is a morphism `Spec Ω ⟶ gmOpen k'`, of the form `gmSpecHom c ϖ`
  (`exists_eq_gmSpecHom`), whose composite with `q` is `Spec Ω → η → 𝔾_m,k` at `e.opposite`.
  Comparing constants and units (`gmSpecHom_comp_kummerConstantMap`,
  `puncturedEndToGm_eq_gmSpecHom`, `gmSpecHom_injective`): `c` restricts to the constants on
  `k`, and `ϖ ^ (-ε n) = t ^ (-ε)` with `ε = e.coordinateExponent`, so `ϖ ^ n = t`. The values of
  `c` are algebraic over `k`, so they lie in `endConstants k`, and `ϖ` is an `n`-th root of `t`
  with `n` prime to the characteristic; both lie in `endTameField k`, so `τ` fixes them and
  hence the image of the evaluation `φ` at `ϖ` over `c`. Therefore `Spec τ` fixes the second
  component of `w₀`, and it fixes the first component, a point of the fibre of `Ē` at
  `gmSpecHom c ϖ ≫ jG = Spec φ`, by `specMap_comp_left_eq_of_mem_fixingSubgroup`, the wild
  inertia being contained in the inertia group.
- `isTameCoverAt_opposite_pushforwardCover`: the local monodromy of `τ` acts on the fibre at
  `gmEndPoint k e.opposite` by precomposition with `endGaloisSpec k τ`
  (`gmLocalMonodromy_smul_left`); apply `comp_left_eq_of_specMap_comp` with `ψ = ι` and the three
  previous statements.
