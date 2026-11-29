# Surjectivity of the local monodromy onto the tame quotient of the punctured line

Module `Langlands.Correspondence.Laumon.TameCoverSurjectivity`, namespace
`Langlands.Henniart.Laumon`. It imports `TameCoverGeneration`, `CompletionRamificationProof`,
`TameInertia` and weil-conjectures's `WeilConjectures.AlgebraicGeometry.FundamentalGroup.WeilGroupDense`.

Notation: `k` is a finite field with `q = Nat.card k` elements and characteristic
`p = ringChar k`, `e` an end, `Ω = endGenericClosure k`,
`Ω̄ = AlgebraicClosure Ω`, `ρ = gmLocalMonodromy k e` and `π₁ = Aut (fiber (gmEndPoint k e))`.

## Main results

- `exists_gmLocalMonodromy_kummerOrConstant`: assume `LocalTameInertiaQuotientStatement`
  (module `Langlands.Correspondence.Laumon.TameInertia`). Then for every `g ∈ π₁` there is
  `σ ∈ Gal(Ω/endField k)` with `g⁻¹ ρ(σ) ∈ coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k)`:
  `g` and `ρ(σ)` act in the same way on the Kummer covers and on the constant covers. This is
  input (B) of `tamePuncturedLineEquivalence_of` (module `TamePuncturedLineReduction`).
- `tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia`:
  `GeometricTameKummerCofinalityStatement.{u} → LocalTameInertiaQuotientStatement.{u} →
  TamePuncturedLineEquivalenceStatement.{u}`. It applies `tamePuncturedLineEquivalence_of` to
  `coverKernel_kummerOrConstant_le_tame` (input (A), module `TameCoverGeneration`) and to
  `exists_gmLocalMonodromy_kummerOrConstant`.

The two statements `GeometricTameKummerCofinalityStatement` and
`LocalTameInertiaQuotientStatement` are hypotheses here; this module does not prove them. The
mathematics is Laumon (1987), (2.1.1), p. 151, and Lemme (2.2.2.1), p. 157. The tame fundamental
group of `𝔾_m` is seen through the constant covers and the Kummer covers (Katz (1986), (1.1)–(1.2),
pp. 71–74). Local monodromy meets it through a Frobenius element and through tame inertia acting
on the roots of `t`.

## Constant covers: input (B1)

- `exists_endGeometricFrobenius`: some `σ ∈ Gal(Ω/endField k)` satisfies `σ(a) ^ q = a` for all
  `a ∈ endConstants k`. It is the image (`completionRestriction`) of the Weil element
  `localGeometricFrobenius`, which has degree one, using clause 3 of
  `henselianCompletionRamification` (module `CompletionRamificationProof`).
- `gmLocalMonodromy_smul_eq_geometricFrobenius`: for such `σ`, `ρ(σ)` acts on the fibres of the
  constant covers `𝔾_m ×_k Spec A` as weil-conjectures's `geometricFrobenius`. The arithmetic
  Frobenius `a ↦ a ^ q` of `A` undoes `ρ(σ)` on the ring maps `A → Ω̄` describing the fibre
  (`fiberConstantCoverEquiv`).
- `autConjHom γ`, `autConjHom_smul`, `continuous_autConjHom`: conjugation `Aut F → Aut F'` along an
  isomorphism `γ : F ≅ F'` of functors to finite sets, and its continuity.
- `coverKernel_normal` (instance) and `coverKernel_isClosed`: the kernel of the action on the covers
  with a property is normal and closed.
- `continuous_gmLocalMonodromy`: `ρ` is continuous.
- `geometricFrobenius_naturality`: isomorphisms of fibre functors commute with the geometric
  Frobenius on constant covers.
- `exists_gmLocalMonodromy_constantCover` (B1): for every `g ∈ π₁` there is `σ` with `g⁻¹ ρ(σ)`
  acting trivially on all constant covers. The proof works at the `k̄`-point `t ≫ proj` of `𝔾_m`,
  where `t` is a `k̄`-point of the geometric fibre, reached through an isomorphism `γ` of fibre
  functors. Let `ρ' = autConjHom γ ∘ ρ` and `C` the kernel on the constant covers. The subgroup
  `S' = ρ'.range ⊔ C = ρ'.range · C` is closed: compact times closed, `C` normal. It contains
  weil-conjectures's Weil group, because a Weil element of degree `n` is `ρ'(σ_F ^ n)` times an
  element of `C`, `σ_F` being the Frobenius above. By weil-conjectures's
  `eq_top_of_forall_mem_weilGroup` (density of the Weil group) `S'` is the whole group, so the
  conjugate of `g` lies in `ρ'(σ) · C`.

## Kummer covers: input (B2)

### The ratio of two roots

For a scheme `Y`, a unit `f` and `n` invertible on `Y`, with weil-conjectures's Kummer cover
`Scheme.kummerFiniteEtale` of the `n`-th roots of `f`:

- `kummerTautologicalRoot`, `kummerTautologicalRoot_pow`, `pointRingHom_kummerTautologicalRoot`:
  the tautological root `u` is an `n`-th root of `f`, and its value at a point is `kummerRoot`.
  `pointRingHom_appTop_ΓSpecIso_inv` and `pointRingHom_comp` evaluate pulled-back functions at
  points.
- `kummerSquare`, `kummerSquareFst`, `kummerSquareSnd`, `kummerSquarePoint`,
  `fiber_map_kummerSquareFst`, `fiber_map_kummerSquareSnd`: the fibre product of the Kummer cover
  with itself, its projections, and its points with given projections.
- `kummerRatio n hf = u₂ u₁ ^ (n - 1) / f`, the ratio `u₂ / u₁` of the two tautological roots. It
  is an `n`-th root of unity (`kummerRatio_pow`), and its value at a point is the ratio of the two
  Kummer roots (`pointRingHom_kummerRatio_eq`, `pointRingHom_kummerRatio`).
- `rootsOfUnityAlgebra k n hn = k[z]/(z ^ n - 1)` is a finite étale `k`-algebra for `n` prime to
  the characteristic (`natCast_isUnit_of_not_dvd`). `kummerRatioMap hn` is the morphism from the
  fibre product of `u ^ n = x` with itself to the constant cover of `rootsOfUnityAlgebra`, given by
  `z ↦ kummerRatio` (`kummerSquareConstants`, `kummerRatio_eval₂`, `kummerRatioHom`,
  `kummerRatioMap_condition`; `eq_toSpecΓ_comp_specMap` and `spec_preimage_comp_specMap` are the
  needed facts on morphisms to spectra). By `fiberConstantCoverEquiv_kummerRatioMap`, the root of
  unity attached to the image of a point is the ratio of its two Kummer roots.
- `kummerRoot_div_smul_of_mem_coverKernel`: an element acting trivially on the constant covers
  preserves the ratio of any two Kummer roots, since it commutes with `kummerRatioMap` and fixes
  the fibre of the constant cover.

### The power maps

- `kummerPow_eval₂`, `kummerPowAlgebraHom`, `kummerPowAlgebraHom_comp_algebraMap`,
  `kummerPowSchemeMap`, `kummerPowMap`: the morphism of Kummer covers `u ↦ u ^ m` from the
  `n m`-th roots to the `n`-th roots of `f`. By `kummerRoot_kummerPowMap` it raises the Kummer
  roots to the `m`-th power.

### Multipliers

Let `g ∈ π₁` act trivially on the constant covers, and let `n` be prime to the characteristic.

- `gmKummerRoot_ne_zero`, `nonempty_fiber_gmKummerCover`: the Kummer roots at the end are nonzero,
  and the fibre of `u ^ n = x` at the end is nonempty.
- `exists_gmKummerRoot_smul_eq_mul`: `g` multiplies all the roots of `u ^ n = x` at the end by one
  factor `c ∈ Ω̄`. `multiplier_pow_eq_one`: `c ^ n = 1`. `multiplier_compat`: the factor `c'` on
  `u ^ (n d) = x` satisfies `c' ^ d = c`, through `kummerPowMap`.
- `exists_unit_multiplier`: the factor is an `n`-th root of unity in `endConstants k`. By
  `exists_tameRoots_multiplier` the factors form an element `ζ` of `TameRoots (endConstants k) p`,
  the compatible families of roots of unity of order prime to `p`. `TameRoots.component_zpow`
  computes the components of powers of `ζ`.

### Realization by inertia

- `exists_inertia_component`: assume `LocalTameInertiaQuotientStatement`. Then every
  `ζ ∈ TameRoots (endConstants k) p` is realized by an inertia element `σ` (fixing
  `endUnramifiedField k`): `σ(ϖ) = ζ_n ϖ` for every `n`-th root `ϖ` of `t`. The isomorphism `θ`
  of the statement is surjective, and the image under `completionRestriction` of absolute inertia
  is the inertia of the end field (clause 1 of `henselianCompletionRamification`).
- `gmKummerRoot_smul_of_component`: suppose `σ` multiplies the `n`-th roots of `t` by the
  components of `ζ ^ ε` (`ε = ±1` the coordinate exponent of `e`). Then `ρ(σ)` multiplies the
  roots of `u ^ n = x` at the end, which are `n`-th roots of `t ^ ε`, by the components of `ζ`.
- `exists_inertia_kummer` (B2): assume `LocalTameInertiaQuotientStatement`. Then every `g` acting
  trivially on the constant covers satisfies `g⁻¹ ρ(σ) ∈ coverKernel (IsKummerOrConstantCover k)`
  for an inertia element `σ`. The element `σ` realizes `ζ ^ ε` for the multipliers `ζ` of `g`, so
  `g` and `ρ(σ)` agree on the Kummer roots (`gmKummerRoot_injective`). On the constant covers both
  act trivially: `σ` fixes the constants (`gmLocalMonodromy_smul_constantCover`).

Finally, `exists_gmLocalMonodromy_kummerOrConstant` first applies (B1) to get `σ₀`, then (B2) to
`ρ(σ₀)⁻¹ g`, and takes `σ = σ₀ σ₁`.

## Sources

Laumon (1987), (2.1.1), p. 151, and Lemme (2.2.2.1), p. 157; Katz (1986), (1.1)–(1.2), pp. 71–74.
