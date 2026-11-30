# The fibre of the Kummer and constant-extension cover at an end

Katz (1986), Lemma (1.3.2), p. 75, and the proof of Main Theorem (1.4.1), p. 77, pull coverings
of `𝔾_m` over `K` back along the composite `𝔾_m,K' → 𝔾_m,K' → 𝔾_m,K` of the `N`-th power map and
the extension of constants, for `N ≥ 1` invertible and `K'` a finite Galois extension of `K`
containing the `N`-th roots of unity. The Library's form of this composite is
`kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k`
(`Langlands.Correspondence.Laumon.KummerConstantMap`), which pulls the coordinate `x` of `𝔾_m,k`
back to `x' ^ (-ε n)`, `ε = e.coordinateExponent`. The module
`Langlands.Correspondence.Laumon.KummerConstantFibre` views this map as a finite étale cover of
`𝔾_m,k` and computes its fibre, and the action of the local monodromy on it, at the geometric
point `gmEndPoint k e₀ : Spec Ω̄ ⟶ gmOpen k` of an end `e₀`, where
`Ω̄ = AlgebraicClosure (endGenericClosure k)`. The computation is derived from the description of
morphisms to `𝔾_m` by units (`Langlands.Correspondence.Laumon.GmUnitMaps`); for a perfect field
`k`, and `n` invertible in a finite separable extension `k'`, it shows that the cover is tame at
every end.

## Statements

Let `k`, `k'` be fields in a universe `u` with an algebra structure of `k'` over `k`, `n : ℕ` and
`e` an end.

- `gmSpecHom_comp_kummerConstantMap`: for a commutative ring `A` in `Type u`, `c : k' →+* A` and
  a unit `a` of `A`,
  `gmSpecHom c a ≫ kummerConstantMap k k' n e =
  gmSpecHom (c.comp (algebraMap k k')) (a ^ (-ε * n))`.
- `endPointUnit k e₀`: the image in `Ω̄` of the unit `endLineUnit k e₀` of the end field, whose
  value is `t ^ ε₀` (`endLineCoordinate k e₀`).
- `gmEndPoint_eq_gmSpecHom`: `gmEndPoint k e₀ = gmSpecHom (endPointConstantHom k) (endPointUnit k e₀)`,
  with `endPointConstantHom k : k →+* Ω̄` the constants
  (`Langlands.Correspondence.Laumon.TameCoverFibres`).
- `not_ringChar_dvd_of_neZero`: for fields `K`, `K'` with an algebra structure of `K'` over `K`
  and `n : ℕ` with `(n : K') ≠ 0`, the characteristic `ringChar K` does not divide `n`.

Assume now `(n : k') ≠ 0` and `k'` finite and separable over `k` (instances `NeZero (n : k')`,
`Module.Finite k k'`, `Algebra.IsSeparable k k'`).

- `kummerConstantCover k k' n e`: the object `ofFiniteEtaleHom (kummerConstantMap k k' n e)` of
  the category of finite étale covers of `gmOpen k`
  (`Langlands.Correspondence.Laumon.CoverStabilizer`).
- `exists_eq_gmSpecHom_of_fiber`: for every point `z` of the fibre of `kummerConstantCover k k' n e`
  at `gmEndPoint k e₀` there are `c : k' →+* Ω̄` and a unit `a` of `Ω̄` with
  `z.left = gmSpecHom c a`, `c.comp (algebraMap k k') = endPointConstantHom k` and
  `a ^ (-ε * n) = endPointUnit k e₀`.
- `gmLocalMonodromy_smul_eq_self_iff`: let `σ` be an element of the Galois group of
  `endGenericClosure k` over `endField k`, `σ̄ = fieldGaloisLift (endField k) (endGenericClosure k) σ`
  its extension to `Ω̄`, and `z` a point of that fibre with `z.left = gmSpecHom c a`. Then
  `gmLocalMonodromy k e₀ σ • z = z` if and only if `σ̄ (c x) = c x` for all `x : k'` and
  `σ̄ a = a`.
- `fieldGaloisLift_apply_eq_of_comp_eq` (for `k` perfect and `k'` finite over `k`): if `σ` fixes
  every element of `endConstants k` and `c : k' →+* Ω̄` satisfies
  `c.comp (algebraMap k k') = endPointConstantHom k`, then `σ̄ (c x) = c x` for all `x : k'`.
- `exists_mem_endTameField_of_zpow_eq` (for any `n ≠ 0` with `ringChar k ∤ n`): if a unit `a` of
  `Ω̄` satisfies `a ^ (-ε * n) = endPointUnit k e₀`, then `a ^ (-ε)` is the image of an element of
  `endTameField k` under `endClosureInclusion k`.
- `isTameCoverAt_kummerConstantCover`: for `k` perfect, `kummerConstantCover k k' n e` is tame at
  every end `e₀` (`IsTameCoverAt k e₀`).

## Proofs

- `gmSpecHom_comp_kummerConstantMap`: by `gm_hom_ext`. The structure morphisms agree by
  `kummerConstantMap_comp_gmStructure`; the coordinate pulls back along `kummerConstantMap` to
  `gmUnit k' ^ (-ε * n)`, and the pullback along `gmSpecHom c a` is a homomorphism of unit groups
  sending `gmUnit k'` to `a`.
- `gmEndPoint_eq_gmSpecHom`: `gmEndPoint k e₀` is `Spec` of `endField k → Ω̄` followed by
  `puncturedEndToGm k e₀ = gmSpecHom _ (endLineUnit k e₀)` (`puncturedEndToGm_eq_gmSpecHom`), and
  `specMap_comp_gmSpecHom` composes them.
- `exists_eq_gmSpecHom_of_fiber`: the underlying morphism of `z` is a morphism
  `Spec Ω̄ ⟶ gmOpen k'`, of the form `gmSpecHom c a` (`exists_eq_gmSpecHom`), whose composite
  with the cover is `gmEndPoint k e₀`; the two previous statements and the injectivity of
  `gmSpecHom` (`gmSpecHom_injective`) give the two conditions.
- `gmLocalMonodromy_smul_eq_self_iff`: the local monodromy acts on the underlying morphism of a
  point by composition with `Spec σ̄` (`gmLocalMonodromy_smul_left`), and
  `Spec σ̄ ≫ gmSpecHom c a = gmSpecHom (σ̄ ∘ c) (σ̄ a)`; conclude by `gmSpecHom_injective`.
- `fieldGaloisLift_apply_eq_of_comp_eq`: `c x` is a root of the minimal polynomial of `x` over
  `k`, read in `Ω̄` through the constants; such roots are fixed by
  `fieldGaloisLift_eq_self_of_eval₂_eq_zero`.
- `exists_mem_endTameField_of_zpow_eq`: `(a ^ (-ε)) ^ n = t ^ ε₀` in `Ω̄`, and
  `exists_mem_endTameField_of_pow_eq` applies.
- `isTameCoverAt_kummerConstantCover`: let `σ` be in the wild inertia, the fixing subgroup of
  `endTameField k`, and `z` a point of the fibre, with data `c`, `a`. The constants lie in the
  tame closure, so `σ̄` fixes the values of `c`. The element `a ^ (-ε)` is the image of an element
  of the tame closure, so it is fixed by `σ̄`, and so is `a = (a ^ (-ε)) ^ (-ε)`, as `ε ^ 2 = 1`.
  By `gmLocalMonodromy_smul_eq_self_iff`, `σ` fixes `z`.
