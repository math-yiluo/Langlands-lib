# Katz's theorem for the henselian end, reduced to two inputs

`SpecialCoverEquivalenceStatement` (`Langlands.Correspondence.Laumon.SpecialCovers`) is the form,
for the henselian end traits of Laumon (1987), (2.2.2), p. 156, of Katz (1986), Main Theorem
(1.4.1), p. 76: for a finite field `k` and an end `e`, pullback along the map from the punctured
end trait to `𝔾_m` is fully faithful on the special covers relative to `e`, and every finite
étale cover of the punctured end trait is isomorphic to the pullback of a special cover.

The module `Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction` proves that this
statement follows from two statements, which it does not prove:

- `GeometricTameKummerCofinalityStatement` (`Langlands.Correspondence.Laumon.TameCovers`): over
  an algebraically closed field, the Kummer covers of `𝔾_m` of exponent prime to the
  characteristic are connected and tame at `0` and at `∞`, and every connected finite étale
  cover tame at `0` and at `∞` is isomorphic to one of them;
- `LaurentKummerGaloisLiftStatement`
  (`Langlands.Correspondence.Laumon.LaurentKummerGaloisLift`): lifting of automorphisms along the
  homomorphism `endKummerMap k k' n` from the end field to `k'((u))`.

The implication is the proposition `SpecialCoverEquivalenceReduction`, proved by
`specialCoverEquivalence_of_cofinality_of_galoisLift`.

## Route

The Library already reduces `SpecialCoverEquivalenceStatement` to a statement on monodromy
(`specialCoverEquivalence_of_monodromy`,
`Langlands.Correspondence.Laumon.SpecialCoverMonodromy`), and that statement to the tame
comparison `TamePuncturedLineEquivalenceStatement` (Laumon, Lemme (2.2.2.1), p. 157) and the
comparison above a tame level `WildLevelComparisonStatement`
(`specialCoverMonodromy_of_wildLevelComparison`,
`Langlands.Correspondence.Laumon.WildLevelComparison`). The tame comparison follows from the
cofinality statement (`tamePuncturedLineEquivalence_of_cofinality_of_localTameInertia`,
`Langlands.Correspondence.Laumon.TameCoverSurjectivity`, with `localTameInertiaQuotient`,
`Langlands.Correspondence.Laumon.TameInertiaProof`). This module proves
`WildLevelComparisonStatement` from the tame comparison and `LaurentKummerGaloisLiftStatement`.

The proof of `WildLevelComparisonStatement` is derived. Like Katz's proof, pp. 77–79, it passes
to the composite `q : 𝔾_m,k' → 𝔾_m,k` of an `n`-th power map and a finite extension of constants
and uses, above `q`, Katz's Proposition (1.4.2) on covers with `p`-group monodromy of
`Spec k'[X]` and `Spec k'((u))`. Unlike it, it does not use descent along
`μ_N(K') ⋊ Gal(K'/K)`: it works with fundamental groups, the tautological point of the cover
`q`, and composite covers; and the level `q` is found for a given tame cover `X`, as a cover
above which the local monodromy fixing a point acts trivially on the fibre of `X`
(`exists_kummerConstant_level`).

Notation: `k` is a finite field, `p = ringChar k`, `e` an end, `F` the fibre functor at
`gmEndPoint k e` on the finite étale covers of `gmOpen k`, `ρ = gmLocalMonodromy k e` the local
monodromy of the Galois group of `endGenericClosure k` over `endField k`,
`Ω̄ = AlgebraicClosure (endGenericClosure k)`, and `fiberKernel F P` the group of automorphisms
of `F` acting trivially on `F.obj P`.

## Statements

- `exists_finite_extension_forall_mem_range`: let `k` be a finite field, `L` a field in the same
  universe, `κ : k →+* L` and `C` a finite subset of `L` whose elements are integral over `k`
  through `κ`. There is a field `k'` in the same universe, finite and separable over `k`, such
  that for every `c : k' →+* L` with `c ∘ algebraMap k k' = κ`, every element of `C` is a value
  of `c`.
- `exists_root_endUniformizer_of_zpow_eq`: let `k` be a field, `M ≠ 0` with `ringChar k ∤ M`,
  `ε = e.coordinateExponent` and `a` a unit of `Ω̄` with `a ^ (-ε * M) = endPointUnit k e`, the
  image of `t ^ ε`. There is `ϖ` in `endGenericClosure k` with `ϖ ^ M` equal to the image of
  the uniformizer `endUniformizer k .zero` such that every `σ` in the Galois group of the end
  field whose extension `fieldGaloisLift _ _ σ` to `Ω̄` fixes `a` satisfies `σ ϖ = ϖ`.
- `exists_kummerConstant_level`: let `X` be a finite étale cover of `gmOpen k` tame at `.zero`
  and at `.infinity`. There are a field `k'`, finite and separable over `k`, and `n ≥ 1` with
  `(n : k') ≠ 0` such that, for every point `z` of the fibre of `kummerConstantCover k k' n e`
  at `gmEndPoint k e` and every `σ`, `ρ σ • z = z` implies `ρ σ ∈ fiberKernel F X`.
- `wildLevelComparison_of_level`: assume `LaurentKummerGaloisLiftStatement` and
  - (`hT2`) for every automorphism `g` of `F` there is `σ` such that `g⁻¹ * ρ σ` acts trivially
    on the fibre of every cover tame at `.zero` and at `.infinity`;
  - (`hT4`) for every `g` in `gmGeometricSubgroup k (gmEndPoint k e)` there is such a `σ` in
    `(endUnramifiedField k).fixingSubgroup`.

  Let `X` be tame at `.zero` and at `.infinity`, and let `k'` (finite and separable over `k`)
  and `n ≥ 1` with `(n : k') ≠ 0` satisfy the conclusion of `exists_kummerConstant_level` for
  `X`. Then the two clauses of `WildLevelComparisonStatement` hold for `k`, `e` and `X`:
  1. for every cover `E` tame at `e.opposite` such that every `g ∈ fiberKernel F X` has a power
     `g ^ p ^ m` in `fiberKernel F E`, every `g ∈ fiberKernel F X` admits `σ` with
     `g⁻¹ * ρ σ ∈ fiberKernel F E`;
  2. for every finite étale cover `D` of `puncturedEnd k e` such that every `σ` with
     `ρ σ ∈ fiberKernel F X` has a `p`-power power of `fieldGaloisToAut _ _ σ` acting trivially
     on the fibre of `D`, there is a special cover `E` relative to `e` such that
     `ρ σ ∈ fiberKernel F E` implies that `fieldGaloisToAut _ _ σ` acts trivially on the fibre
     of `D`.
- `wildLevelComparison_of_tame_of_galoisLift`: `TamePuncturedLineEquivalenceStatement` and
  `LaurentKummerGaloisLiftStatement` imply `WildLevelComparisonStatement`.
- `SpecialCoverEquivalenceReduction`: the proposition
  `GeometricTameKummerCofinalityStatement → LaurentKummerGaloisLiftStatement →
  SpecialCoverEquivalenceStatement`, all three at the same universe.
- `specialCoverEquivalence_of_cofinality_of_galoisLift`: `SpecialCoverEquivalenceReduction`
  holds.

## Proofs

- `exists_finite_extension_forall_mem_range`: let `k'` be the subfield of `L` generated over
  `k` by `C`. It is finite-dimensional over `k` (`IntermediateField.finiteDimensional_adjoin`),
  hence a finite field, and every extension of finite fields is Galois. A homomorphism
  `c : k' → L` extending `κ` is a `k`-embedding, and its image is `k'` itself because `k'` is
  normal over `k` (`AlgHom.fieldRange_of_normal`); the image contains `C`.
- `exists_root_endUniformizer_of_zpow_eq`: by `exists_mem_endTameField_of_zpow_eq`
  (`Langlands.Correspondence.Laumon.KummerConstantFibre`) there is `ϖ'` in
  `endGenericClosure k` whose image in `Ω̄` is `a ^ (-ε)`; then `ϖ' ^ M` has image
  `a ^ (-ε M) = t ^ ε`, so `ϖ' ^ M = t ^ ε` and `ϖ = ϖ' ^ ε` satisfies `ϖ ^ M = t`, as
  `ε * ε = 1`. If the extension of `σ` fixes `a`, it fixes the image `a ^ (-ε)` of `ϖ'`, so
  `σ ϖ' = ϖ'` (`fieldGaloisLift_algebraMap` and the injectivity of `endGenericClosure k → Ω̄`)
  and `σ ϖ = ϖ`.
- `exists_kummerConstant_level`: the cover `X` is tame at `e`
  (`isTameCoverAt_zero_and_infinity_iff`), so the subgroup `S` of the `σ` with
  `ρ σ ∈ fiberKernel F X` is open (`gmLocalMonodromy_continuous`, `isOpen_fiberKernel`) and
  contains the wild inertia. By `exists_tame_exponent_of_endWildInertia_le`
  (`Langlands.Correspondence.Laumon.EndTameGalois`) there are `M ≥ 1` prime to `p` and a finite
  set `C` of constants such that every `σ` fixing `C` pointwise and some `M`-th root of the
  uniformizer lies in `S`. Take `n = M` and for `k'` the extension given by
  `exists_finite_extension_forall_mem_range` for the images of `C` in `Ω̄` and the constants
  `endPointConstantHom k : k → Ω̄`. A point `z` of the fibre of `kummerConstantCover k k' n e`
  is `gmSpecHom c a` with `c` extending the constants and `a ^ (-ε n) = t ^ ε`
  (`exists_eq_gmSpecHom_of_fiber`), and `ρ σ • z = z` means that the extension of `σ` to `Ω̄`
  fixes the values of `c` and `a` (`gmLocalMonodromy_smul_eq_self_iff`). The images of the
  elements of `C` are values of `c`, so `σ` fixes `C`; and `σ` fixes the `M`-th root of the
  uniformizer of `exists_root_endUniformizer_of_zpow_eq`. Hence `σ ∈ S`.
- `wildLevelComparison_of_level`: write `q = kummerConstantMap k k' n e`,
  `P = kummerConstantCover k k' n e`, `x̄ = laurentPoint k'`, `y = x̄ ≫ laurentLoc k'` and
  `ψ = endClosureLaurentMap k k' n`; then `y ≫ q = Spec ψ ≫ gmEndPoint k e`
  (`laurentPoint_comp_laurentLoc_comp_kummerConstantMap`). Let `z₀` be the point of the fibre of
  `P` at `gmEndPoint k e` with `Spec ψ ≫ z₀ = y`; it corresponds to
  `tautologicalPoint q y`. The cover `P` is tame at `0` and `∞`
  (`isTameCoverAt_kummerConstantCover`).
  - Every automorphism `g` of `F` fixing `z₀` lies in `fiberKernel F X`: by `hT2`,
    `g⁻¹ * ρ σ` acts trivially on the fibres of `P` and of `X` for some `σ`; then `ρ σ` fixes
    `z₀`, so `ρ σ ∈ fiberKernel F X` by the hypothesis on the level, and `g` is the product of
    `ρ σ` and the inverse of `g⁻¹ * ρ σ`.
  - Clause 1. Let `E` be as in the clause. The cover `q^* E` has `p`-group monodromy at `y`: for
    an automorphism `h` of the fibre functor at `y`, let `r` be the automorphism of `F` related
    to `pullbackPathHom q y h` along `ψ` (`ActRel.exists_left`); `pullbackPathHom q y h` fixes
    the tautological point (`pullbackPathHom_smul_tautologicalPoint`), so `r` fixes `z₀`
    (`ActRel.smul_eq_self_iff`), `r ∈ fiberKernel F X`, a power `r ^ p ^ m` acts trivially on
    the fibre of `E`, and `h ^ p ^ m` acts trivially on the fibre of `q^* E`
    (`ActRel.pow`, `ActRel.mem_fiberKernel_iff`, `mem_fiberKernel_pullback_iff`). Now let `g`
    be any automorphism of `F`. By `hT2` there is `σ₁` such that `μ = (g⁻¹ * ρ σ₁)⁻¹` acts
    trivially on the tame covers, in particular fixes `z₀`. The automorphism `μ'` of the fibre
    functor at `y ≫ q` related to `μ` along `ψ` (`ActRel.exists_right`) fixes the tautological
    point, so `μ' = pullbackPathHom q y h` for some `h`
    (`stabilizer_tautologicalPoint_le_range`,
    `Langlands.Correspondence.Laumon.CoverStabilizer`). By
    `exists_gmLocalMonodromy_of_actRel_pullbackPathHom`
    (`Langlands.Correspondence.Laumon.KummerLevelImage`) there is `σ₂` with
    `μ⁻¹ * ρ σ₂ ∈ fiberKernel F E`, that is, `g⁻¹ * ρ (σ₁ σ₂) ∈ fiberKernel F E`.
  - Clause 2. Let `D` be as in the clause and `Sj` the spectrum of `endKummerMap k k' n`. The
    cover `Sj^* D` has `p`-group monodromy at `x̄`: for an automorphism `g` of the fibre functor
    at `x̄` there is `σ` with `fieldGaloisToAut _ _ σ` related to `pullbackPathHom Sj x̄ g` along
    `ψ` (`exists_actRel_fieldGaloisToAut_pullbackPathHom`); then `ρ σ` is related to
    `pullbackPathHom q y (pullbackPathHom (laurentLoc k') x̄ g)`
    (`actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut`), which fixes the tautological point,
    so `ρ σ` fixes `z₀` and lies in `fiberKernel F X`; a `p`-power power of
    `fieldGaloisToAut _ _ σ` acts trivially on the fibre of `D`, and the same power of `g` acts
    trivially on the fibre of `Sj^* D`. Conclude by
    `exists_specialCover_of_hasPGroupMonodromy_pullback`
    (`Langlands.Correspondence.Laumon.KummerLevelSpecial`).
- `wildLevelComparison_of_tame_of_galoisLift`: `hT2` and `hT4` are the second and fourth clauses
  of `TamePuncturedLineEquivalenceStatement`; take the level of `exists_kummerConstant_level`
  and apply `wildLevelComparison_of_level`.
- `specialCoverEquivalence_of_cofinality_of_galoisLift`: as described under "Route".
