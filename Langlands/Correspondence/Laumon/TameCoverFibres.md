# Fibres of the Kummer and constant covers of `𝔾_m` at the ends

Module `Langlands.Correspondence.Laumon.TameCoverFibres`, namespace `Langlands.Henniart.Laumon`.

The module `Langlands.Correspondence.Laumon.TameCovers` defines the punctured line
`𝔾_m = gmOpen k`, the geometric point `gmEndPoint k e : Spec Ω̄ → 𝔾_m` of an end `e`, with
`Ω = endGenericClosure k` the separable generic closure of the end field and
`Ω̄ = AlgebraicClosure Ω`, the local monodromy
`gmLocalMonodromy k e : Gal(Ω/endField k) →* Aut (fiber (gmEndPoint k e))`, the Kummer covers
`gmKummerCover k n hn` (`u ^ n = x`) and tameness at an end (`IsTameCoverAt`). This module
computes the fibres at the ends of the Kummer covers and of the constant covers
`𝔾_m ×_k Spec A` of weil-conjectures (`AlgebraicGeometry.Scheme.FiniteEtale.constantCover`).

Laumon (1987), Lemme (2.2.2.1), p. 157, compares the two-ended tame groups by restricting the
geometric Kummer cover `v ^ N = u` along the punctured henselian trait at `0`, where it is given
by the same equation; the tame inertia quotient is defined by the action on the prime-to-`p`
roots of a uniformizer ((2.1.1), p. 151). Katz (1986), (1.1.4.1), p. 72, is the constant-field
exact sequence `1 → π₁(𝔾_m ⊗ K^sep) → π₁(𝔾_m) → Gal(K^sep/K) → 1` and (1.1.5.1), p. 73, its form
for covers tame at `0`; (1.2.1)–(1.2.3), pp. 73–74, give the geometric monodromy interpretation
of the kernel. The computations of this module are derived from the definitions: the evaluation
of the tautological root at `x = t ^ ε` (at `∞` through the inverse coordinate `ε = -1`), the
tameness of the Kummer covers for every field under the Library's `IsTameCoverAt`, and the fibre
of `constantCover (gmStructure k) A` by ring maps from `A` (the pullback of `Spec A`). No
hypothesis beyond those written is used.

## The action of the local monodromy

- `gmLocalMonodromy_smul_left`: for every finite étale cover `E` of `𝔾_m` and every point `x` of
  its fibre at `gmEndPoint k e`, `(gmLocalMonodromy k e σ • x).left = endGaloisSpec k σ ≫ x.left`,
  where `endGaloisSpec k σ` is the spectrum of the extension `fieldGaloisLift` of `σ` to `Ω̄`.
  This unfolds weil-conjectures's `pullbackPathHom` and the Library's `fieldGaloisToAut`.
- `endGaloisSpec_comp_gmEndPoint`: `endGaloisSpec k σ ≫ gmEndPoint k e = gmEndPoint k e`.

## Points as ring maps

- `spec_preimage_comp_toSpecΓ`, `pointRingHom_eq`: the ring map `Γ(Y) → Ω` of a geometric point
  `s` (weil-conjectures's `AlgebraicGeometry.Scheme.pointRingHom`) is the pullback `s^*`
  followed by `Γ(Spec Ω) ≅ Ω`; `spec_preimage_specMap_comp` and `pointRingHom_specMap_comp`
  describe precomposition with `Spec ψ`.
- `fiberRingHom`, `appTop_comp_fiberRingHom`, `fiberRingHomEquiv`: over an affine scheme `Y`, the
  points of the geometric fibre at `s` of a finite étale `Y`-scheme `P` are exactly the ring maps
  `Γ(P) → Ω` restricting to the ring map of `s` on `Γ(Y)`. The instance
  `isAffine_finiteEtale_obj_left` records that `P` is affine.
- `fiberRingHom_of_left_eq`, `fiberRingHom_gmLocalMonodromy_smul`: precomposition with `Spec ψ`
  composes the ring map with `ψ`; at the ends, the local monodromy of `σ` composes it with the
  extension of `σ` to `Ω̄`.

## The ends

- `FourierEnd.coordinateExponent_mul_self`: `ε * ε = 1` for the exponent `ε = ±1` of an end.
- `endUniformizer_coe_ne_zero`: the uniformizer `t` is nonzero in `endField k` (it is the image of
  the variable of `RatFunc k`). The Library's `endUniformizer_ne_zero` (module `EndRingSimplePoints`)
  is the corresponding statement in `endRing k`.
- `isoSpecPolynomial_inv_appTop_lineCoordinate`, `endPointPolynomialHom`, `gmEndPoint_comp_ι`:
  `gmEndPoint k e` followed by `𝔾_m → 𝔸¹` is the spectrum of `k[X] → Ω̄`, `X ↦ t ^ ε`.
- `pointRingHom_gmEndPoint_gmCoordinate`: the coordinate `x` of `𝔾_m` takes the value
  `t ^ ε = endLineCoordinate k e` at `gmEndPoint k e`.
- `endPointConstantHom`, `gmEndPoint_comp_gmStructure`, `baseRingHom_gmEndPoint`: over `Spec k`,
  `gmEndPoint k e` is the spectrum of the constants `k → endField k → Ω̄`.
- `gmEndPoint_dualZero`, `gmEndPoint_dualInfinity`, `gmLocalMonodromy_dualZero`,
  `gmLocalMonodromy_dualInfinity`, `isTameCoverAt_dualZero_iff`,
  `isTameCoverAt_dualInfinity_iff`: the ends `0'` and `∞'` of the dual line have the geometric
  points, local monodromy and tameness of `0` and `∞`, the coordinate being `t ^ ε` with the same
  `ε` (all by `rfl`).

## Kummer covers

For a scheme `Y`, a unit `f` and `n` invertible on `Y`, `kummerRoot` sends a point `x` of the
geometric fibre at `s` of weil-conjectures's Kummer cover `Scheme.kummerFiniteEtale` (the scheme
of `n`-th roots of `f`) to the value at `x` of the tautological root.

- `kummerRoot_pow`: `kummerRoot x ^ n` is the value of `f` at `s`.
- `kummerRoot_injective`, `exists_kummerRoot_eq`: the fibre is in bijection with the `n`-th roots
  of the value of `f`.
- `kummerRoot_of_left_eq`: precomposition with `Spec ψ` applies `ψ` to the root.

At the end `e`, `gmKummerRoot k e n hn` is `kummerRoot` for the Kummer cover `u ^ n = x`.

- `gmKummerRoot_pow`, `gmKummerRoot_injective`, `exists_gmKummerRoot_eq`: the fibre of
  `gmKummerCover k n hn` at `gmEndPoint k e` is the set of `n`-th roots of `t ^ ε` in `Ω̄`.
- `gmKummerRoot_smul`: the local monodromy acts on these roots through `fieldGaloisLift`.
- `exists_algebraMap_eq_of_pow_eq`: an `n`-th root in `AlgebraicClosure Ω` of a nonzero `a ∈ K`,
  `n` invertible in `K` and `Ω` separably closed, comes from an `n`-th root of `a` in `Ω`, since
  `X ^ n - a` is separable and `AlgebraicClosure Ω` is purely inseparable over `Ω`.
- `exists_mem_endTameField_of_pow_eq`: for `n` prime to the characteristic, the `n`-th roots of
  `t ^ ε` in `Ω̄` come from elements of the tame closure `endTameField k` (`endClosureInclusion k`
  is the inclusion `Ω → Ω̄`): for `ϖ'` with `ϖ' ^ n = t ^ ε`, `ϖ' ^ ε` is an `n`-th root of `t`.
- `isTameCoverAt_gmKummerCover`: the Kummer cover `u ^ n = x` is tame at every end, for every
  field `k` and every `n ≥ 1` prime to the characteristic.

## Constant covers

- `exists_algebraMap_eq_of_isIntegral`: over a perfect field `K`, an element of
  `AlgebraicClosure Ω` integral over `K` comes from an element of `Ω` integral over `K`.
- `exists_mem_endConstants_of_eval₂_eq_zero`, `fieldGaloisLift_eq_self_of_eval₂_eq_zero`: over a
  perfect field `k`, a root in `Ω̄` of a monic polynomial over `k` (through `endPointConstantHom`)
  comes from `endConstants k`, and is fixed by the extension of every `σ` fixing the constants.
- `endConstants_le_endTameField`, `endConstants_le_endUnramifiedField`: the constants lie in the
  tame closure and in the maximal unramified subextension.
- `fiberConstantCoverEquiv_gmLocalMonodromy_smul`: on the description of the fibre of
  `constantCover (gmStructure k) A` by ring maps `A → Ω̄` (weil-conjectures's
  `fiberConstantCoverEquiv`), the local monodromy acts by composition with the extension of `σ`.
- `gmLocalMonodromy_smul_constantCover`: over a perfect field, if `σ` fixes `endConstants k`, its
  local monodromy fixes every point of the fibres of the constant covers.
- `isTameCoverAt_constantCover`: over a perfect field, the constant covers are tame at every end.

## The geometric fundamental group

- `endGaloisSpec_comp_left_of_fiber`: over a perfect field, if `σ` fixes `endConstants k`, the
  extension of `σ` fixes every point `Spec Ω̄ → P` over `gmEndPoint k e ≫ gmStructure k` of a
  finite étale `k`-scheme `P`; the values of `Γ(P)` at such a point are integral over `k`.
- `gmLocalMonodromy_mem_gmGeometricSubgroup`,
  `gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup`: over a perfect field, the
  local monodromy of an automorphism fixing the constants, in particular of an element of the
  inertia group `(endUnramifiedField k).fixingSubgroup`, lies in the geometric fundamental group
  `gmGeometricSubgroup k (gmEndPoint k e)`. Over a finite field this is the third conjunct of
  `TamePuncturedLineEquivalenceStatement` (the geometric clause of that Library statement); it
  corresponds to the geometric map in the diagram preceding Laumon, Lemme (2.2.2.1), p. 157,
  while the lemma itself asserts that the induced arithmetic and geometric tame quotient maps are
  isomorphisms.
