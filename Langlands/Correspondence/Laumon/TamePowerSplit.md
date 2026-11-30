# Tame covers become split after a power map

The module `Langlands.Correspondence.Laumon.TamePowerSplit` proves `exists_pow_forall_fiber_mem_range`:
for an algebraically closed field `κ` and a finite étale cover `E` of `𝔾_m` tame at `0` and at `∞`
(`IsTameCoverAt`), there is `N ≥ 1` prime to the characteristic such that, for `e ∈ {0, ∞}`, every
point `y` of `E` over `gmEndPoint κ e ≫ gmPowMap κ N` has ring map `Γ(E) → Ω̄` with values in the
image of `endField κ`.

## Proof

1. `exists_mem_endTameField_of_isTameCoverAt`: a point `x` of `E` over `gmEndPoint κ e` is defined
   over the separable generic closure (`exists_fiber_specMap_comp_eq`, with
   `gmEndPoint_eq_specMap_comp`), and tameness makes its values fixed by the wild inertia
   (`fiberRingHom_gmLocalMonodromy_smul`, `fieldGaloisLift_algebraMap`), so they lie in
   `endTameField κ` (`mem_endTameField_of_forall_wildInertia`).
2. `exists_tameRoot_forall_fiber`: the fibre is finite and `Γ(E)` is a finitely generated algebra
   over `Γ(𝔾_m)`, whose values lie in the end field (`pointRingHom_gmEndPoint_mem`); so one radical
   extension `F(ϖ)`, `ϖ ^ M = t`, `M ≥ 1` prime to the characteristic, contains all the values
   (`exists_tameRoot_of_finite`).
3. `exists_fiber_eq_closurePowerMap`: a point over `gmEndPoint κ e ≫ gmPowMap κ N =
   Spec ĵ ≫ gmEndPoint κ e` is `Spec ĵ ≫ x` for a point `x` over `gmEndPoint κ e`.
4. `closurePowerMap_mem_range_of_mem_adjoin`: if `M ∣ N`, `ĵ` maps `F(ϖ)` into the end field:
   `ĵ ϖ` is an `M`-th root of `t ^ N`, so `t ^ (N / M)` times a root of unity, which is a constant
   (`mem_range_endPointConstantHom_of_pow_eq_one`).
5. Take `N` the product of the exponents `M` at `0` and at `∞`.

This is the classical reduction of a tame cover to an unramified one by a Kummer pullback
(Abhyankar's lemma), carried out here on the fibres at the ends; no published statement is
followed.
