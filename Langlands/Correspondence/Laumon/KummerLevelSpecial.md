# Special covers from covers of the punctured end above a Kummer level

Katz (1986), Main Theorem (1.4.1), p. 76, asserts that every finite étale covering of the
punctured neighbourhood of infinity `Spec K((T⁻¹))` is the restriction of a special covering of
`𝔾_m`. In its proof, pp. 77–78, for `N ≥ 1` invertible in `K` and a finite Galois extension
`K'/K` containing the `N`-th roots of unity, the coverings of `Spec K((T⁻¹))` whose inverse image
under the `N`-th power map and the extension of constants has `p`-group monodromy are identified,
by descent, with coverings of `Spec K'((T⁻¹))` with `p`-group monodromy carrying an action of
`G = μ_N(K') ⋊ Gal(K'/K)`; the corresponding special coverings of `𝔾_m` are identified with
coverings of the affine line over `K'` with `p`-group monodromy carrying an action of `G`; and
the two are compared by Proposition (1.4.2), p. 79.

The module `Langlands.Correspondence.Laumon.KummerLevelSpecial` proves the corresponding
statement for the henselian end of the Library, in terms of monodromy
(`exists_specialCover_of_hasPGroupMonodromy_pullback`). The proof is derived. In place of the
descent it uses the composite cover `Z → 𝔾_m,k' → 𝔾_m,k`
(`Langlands.Correspondence.Laumon.PushforwardCover`) of the restriction `Z` to `𝔾_m,k'` of the
covering of the affine line; that this composite cover controls the given cover of the punctured
end requires the lifting of automorphisms `LaurentKummerGaloisLiftStatement`
(`Langlands.Correspondence.Laumon.LaurentKummerGaloisLift`), which is a hypothesis of the
theorems below and is not proved in this module.

Notation: `k` is a field, `k'` a field with an algebra structure over `k`, `n ≥ 1`, `e` an end,
`q = kummerConstantMap k k' n e : gmOpen k' ⟶ gmOpen k`, `Λ = LaurentSeries k'`,
`Λ̄ = AlgebraicClosure Λ`, `x̄ = laurentPoint k' : Spec Λ̄ ⟶ Spec Λ`,
`loc = laurentLoc k' : Spec Λ ⟶ gmOpen k'`, `y = x̄ ≫ loc`,
`jG = gmToSpecPolynomial k' : gmOpen k' ⟶ Spec k'[X]`, `Sj` the spectrum of
`endKummerMap k k' n : endField k →+* Λ`, `Ω̄ = AlgebraicClosure (endGenericClosure k)`,
`ψ = endClosureLaurentMap k k' n : Ω̄ →+* Λ̄`, `ρ = gmLocalMonodromy k e`,
`φ = fieldGaloisToAut (endField k) (endGenericClosure k)`, `F` the fibre functor at
`gmEndPoint k e` and `F'` the fibre functor at
`fieldGeometricPoint (endField k) (endGenericClosure k)`. The relation `ActRel` is that of
`Langlands.Correspondence.Laumon.FiberAutomorphismTransport`, and `fiberKernel F P` is the group
of automorphisms of `F` acting trivially on `F.obj P`.

## Statements

- `ActRel.smul_eq_self_iff`: let `s`, `s' = Spec χ ≫ s` be geometric points of a scheme, for a
  homomorphism `χ` of separably closed fields in `Type u`, and `b`, `b'` automorphisms of their
  fibre functors with `ActRel χ b b'`. If points `z`, `z'` of the fibres of a cover at `s`, `s'`
  satisfy `z' = Spec χ ≫ z` on underlying morphisms, then `b' • z' = z'` if and only if
  `b • z = z`.
- `actRel_pullbackPathHom_of_specMap_comm`: let `f : X ⟶ Y` be a morphism of schemes,
  `χ : Ω₁ →+* Ω₂` a homomorphism of separably closed fields in `Type u`, `s : Spec Ω₁ ⟶ Y` and
  `x : Spec Ω₂ ⟶ X`. Let `τ`, `α` be ring automorphisms of `Ω₁`, `Ω₂` with `α (χ a) = χ (τ a)`
  for all `a`, and `b`, `g` automorphisms of the fibre functors at `s`, `x` such that `b • z`
  has underlying morphism `Spec τ ≫ z` and `g • z` has underlying morphism `Spec α ≫ z`, for
  every point `z` of every fibre. Then `ActRel χ b (pullbackPathHom f x g)`.
- `pullbackPathHom_smul_tautologicalPoint`: for a finite étale morphism `q' : Y ⟶ X`, a
  geometric point `y'` of `Y` and an automorphism `a` of the fibre functor at `y'`,
  `pullbackPathHom q' y' a` fixes `tautologicalPoint q' y'`
  (`Langlands.Correspondence.Laumon.CoverStabilizer`).
- `exists_actRel_fieldGaloisToAut_of_smul_eq`: assume `LaurentKummerGaloisLiftStatement`. Let
  `k'` be finite and separable over `k` and `(n : k') ≠ 0`. Let `z₀` be a point of the fibre of
  `kummerConstantCover k k' n e` at `gmEndPoint k e` with `Spec ψ ≫ z₀ = y` on underlying
  morphisms, and `σ` an element of the Galois group of the end field with `ρ σ • z₀ = z₀`. Then
  there is an automorphism `g` of the fibre functor at `x̄` with
  `ActRel ψ (φ σ) (pullbackPathHom Sj x̄ g)`.
- `exists_specialCover_of_hasPGroupMonodromy_pullback`: assume
  `LaurentKummerGaloisLiftStatement`. Let `k` be a finite field, `p = ringChar k`, `k'` finite
  and separable over `k` and `(n : k') ≠ 0`. Assume that for every `g` in
  `gmGeometricSubgroup k (gmEndPoint k e)` there is `σ` in
  `(endUnramifiedField k).fixingSubgroup` such that `g⁻¹ * ρ σ` acts trivially on the fibre of
  every cover tame at `.zero` and at `.infinity`. Let `D` be a finite étale cover of
  `puncturedEnd k e` such that `Sj^* D` has `p`-group monodromy at `x̄`. Then there is a finite
  étale cover `E` of `gmOpen k` with `specialCover k e E` such that, for every `σ`,
  `ρ σ ∈ fiberKernel F E` implies `φ σ ∈ fiberKernel F' D`.

## Proofs

- `ActRel.smul_eq_self_iff`: the relation gives `b' • z' = Spec χ ≫ (b • z)` on underlying
  morphisms, and `z ↦ Spec χ ≫ z` is injective (`left_injective_of_specMap_comp`).
- `actRel_pullbackPathHom_of_specMap_comm`: for a point `z` of the fibre of a cover `P` of `Y`
  at `s` and a point `z'` of its fibre at `x ≫ f` with `z' = Spec χ ≫ z`, the point
  `pullbackPathHom f x g • z'` has underlying morphism `Spec α ≫ z'`
  (`pullbackPathHom_smul_left` and the hypothesis on `g`), and
  `Spec α ≫ Spec χ ≫ z = Spec χ ≫ Spec τ ≫ z`, the underlying morphism of `Spec χ ≫ (b • z)`.
- `pullbackPathHom_smul_tautologicalPoint`: the tautological point is the image, under the
  morphism `pushforwardCoverProj`, of the point of the fibre of the composite cover `Y → Y → X`
  (of the identity cover of `Y`) attached to the point `y'` of the fibre of the identity cover;
  by `pullbackPathHom_smul_pushforwardPoint` its image under `pullbackPathHom q' y' a` is
  attached to `a • y'`, and the fibre of the identity cover has only the point `y'`.
- `exists_actRel_fieldGaloisToAut_of_smul_eq`: write `z₀ = gmSpecHom c a`
  (`exists_eq_gmSpecHom_of_fiber`, `Langlands.Correspondence.Laumon.KummerConstantFibre`). The
  hypothesis on `z₀` and `gmSpecHom_injective` give `ψ ∘ c = (k' → Λ → Λ̄)` and `ψ a = u⁻¹`, so
  the elements mapped by `ψ` to constants `c' : k'` are the `c c'`, and the element mapped to
  the variable `u` is `a⁻¹`. As `ρ σ` fixes `z₀`, the extension `σ̄` of `σ` to `Ω̄` fixes the
  values of `c` and `a` (`gmLocalMonodromy_smul_eq_self_iff`). By
  `LaurentKummerGaloisLiftStatement` there is an automorphism `α` of `Λ̄` over `Λ` with
  `α ∘ ψ = ψ ∘ σ̄`. Let `g = fiberAutOfRingEquiv x̄ α _`
  (`Langlands.Correspondence.Laumon.TameExtendOverOrigin`); `φ σ` acts by precomposition with
  `Spec σ̄` (`fieldGaloisToAut_hom_app_left`), and `actRel_pullbackPathHom_of_specMap_comm`
  applies.
- `exists_specialCover_of_hasPGroupMonodromy_pullback`: by the essential surjectivity clause of
  `artinSchreierCoverComparison` (`Langlands.Correspondence.Laumon.KummerLevelImage`) for
  `R = k'`, there is a cover `Ē` of `Spec k'[X]` with `p`-group monodromy whose inverse image to
  `Spec Λ` is isomorphic to `Sj^* D`. Let `Z = jG^* Ē` be its restriction to `gmOpen k'`,
  `E₀ = pushforwardCover q Z` and `E = E₀ ⨿ kummerConstantCover k k' n e`.
  - `E` is special. The cover `kummerConstantCover k k' n e` is tame at every end
    (`isTameCoverAt_kummerConstantCover`) and `E₀` is tame at `e.opposite`
    (`isTameCoverAt_opposite_pushforwardCover`,
    `Langlands.Correspondence.Laumon.OriginInertiaAction`), so `E` is tame at `e.opposite`
    (`isTameCoverAt_coprod`). An automorphism of `F` acting trivially on the fibre of
    `kummerConstantCover k k' n e` has a `p`-power power acting trivially on the fibre of `E₀`
    (`exists_pow_mem_fiberKernel_pushforwardCover`, as `Z` has `p`-group monodromy at every
    geometric point by `hasPGroupMonodromy_pullback` and
    `hasPGroupMonodromy_of_hasPGroupMonodromy`), hence of `E` (`fiberKernel_coprod`). Conclude by
    `specialCover_of_tame_level` (`Langlands.Correspondence.Laumon.SpecialCoverCriterion`).
  - Let `ρ σ` act trivially on the fibre of `E`, hence on those of `E₀` and of
    `kummerConstantCover k k' n e`. Let `z₀` be the point of the fibre of the latter with
    `Spec ψ ≫ z₀ = y` (`existsUnique_specMap_comp_left`); `ρ σ` fixes it, so the previous
    statement gives `g` with `ActRel ψ (φ σ) (pullbackPathHom Sj x̄ g)`. Then
    `pullbackPathHom q y (pullbackPathHom loc x̄ g)` is related to `ρ σ` along `ψ`
    (`actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut`), so it acts trivially on the fibre of
    `E₀` (`ActRel.mem_fiberKernel_iff`), and `pullbackPathHom loc x̄ g` acts trivially on the
    fibre of `Z`
    (`mem_fiberKernel_of_pullbackPathHom_mem_fiberKernel_pushforwardCover`). Passing to
    `Spec k'[X]` and back along `Spec Λ → Spec k'[X]`, which is `loc ≫ jG`
    (`laurentLoc_comp_gmToSpecPolynomial`, `mem_fiberKernel_pullback_iff`), `g` acts trivially on
    the fibre of the inverse image of `Ē` to `Spec Λ`, hence on that of the isomorphic cover
    `Sj^* D` (`fiberKernel_eq_of_iso`), so `pullbackPathHom Sj x̄ g` acts trivially on the fibre
    of `D`, and so does `φ σ` (`ActRel.mem_fiberKernel_iff`).
