# The kernel of `i(π)(φ) ∘ A` for a `κ`-intertwiner

Module `Langlands.BaseChange.KappaVanDijk.Kernel`, namespace
`Langlands.BaseChange.KappaVanDijk`. It supplies the kernel computation used by
`Langlands.BaseChange.KappaVanDijk` to prove `KappaVanDijkStatement`.

Setting: `F` is a nonarchimedean local field, `κ : Fˣ → Circle` a continuous character, `B` a
block shape of `n`, `π i` admissible representations of the blocks `GL_{n_i}(F)` on spaces
`V i`, and `A i : V i → V i` `ℂ`-linear operators with `IsKappaIntertwiner κ (π i) (A i)`,
i.e. `A i ≠ 0` and `π_i(g) A_i = κ(det g) A_i π_i(g)` for every `g`; the results below use only
the intertwining equation. Write `G = GL_n(F)`, `M = B.Levi F`,
`U = B.unipotentSubgroup F`, `K = GL_n(𝒪_F)` (`integralGL F n`), `ρ = π₁ ⊗ ⋯ ⊗ π_r`
(`B.blockTensor π`), `A_M = A₁ ⊗ ⋯ ⊗ A_r` (`leviTensorOperator B A`), `i(π)` the normalized
product induction `(LocalFieldData.ofInstances F).normalizedProductInduced B π` and
`A = inducedKappaIntertwiner B κ hκ π A hA`, the operator `(A f)(g) = κ(det g) A_M(f(g))` of
Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine angew. Math.
645 (2010), 3.5.

The module reuses the kernel functions, levels and measure facts of the σ-twisted van Dijk
formula (modules `Langlands.BaseChange.TwistedVanDijk.*`, namespace
`Langlands.BaseChange.TwistedVanDijk`) for the identity automorphism `σ = 1` of `F`
(`(1 : F ≃ₐ[F] F)`, whose entrywise action is the identity, `entrywiseAut_one_apply`). For
`σ = 1` a `Level 1 φ` is a compact open subgroup `K' ≤ K` under which `φ` is invariant on both
sides; `L.Cosets` is `K/K'`, finite, and `L.rep x ∈ K` is a chosen representative of `x`.

## Levels on which `κ ∘ det` is trivial

- `entrywiseAut_one_symm_apply`: the entrywise action of `(1 : F ≃ₐ[F] F).symm` is the identity.
- `exists_kappaLevel`: every test function `φ` on `G` has a level `L` with
  `κ(det k) = 1` for all `k ∈ L.K'`. Proof: intersect the level of `exists_level` with the open
  subgroup `kappaDeterminantKernel κ hκ n`, the kernel of `κ ∘ det`; the invariance and
  `σ`-stability conditions pass to the intersection.

## The kernel

- `kernelValue_one`: for `σ = 1`, the Library's `kernelValue` is
  `k(g, y)(m) = δ_P(m)^{1/2} ∫_U φ(g⁻¹ m u y) du`, with `δ_P^{1/2}` the Levi half modulus
  `(LocalFieldData.ofInstances F).leviHalfModulus B`.
- `kappaKernelTest B μU κ L g y` is the test function `κ(det y) k(g, y)` on `M`
  (`kappaKernelTest_apply`); it is the kernel `Φ_{g,y}` of the statement's Markdown.
- `kappaKernelTest_mul`: for `p` in the parabolic with Levi component `p_M`,
  `Φ_{p g, y} = δ_P(p_M)^{1/2} · (left translate of Φ_{g,y} by p_M)`
  (from `kernelValue_entrywiseAut_mul`).
- `kappaKernelTest_mul_right_left`: `Φ_{g k, y} = Φ_{g, y}` for `k ∈ K'` (left invariance of
  `φ`, `kernelTest_mul_right_left`).
- `kappaKernelTest_mul_right_right`: `Φ_{g, y k} = Φ_{g, y}` for `k ∈ K'`, when `κ ∘ det` is
  trivial on `K'` (right invariance of `φ`, `kernelTest_mul_right_right`, and
  `κ(det(y k)) = κ(det y)`).

## The kernel operator and the compact operator

- `kappaKernelOperator B μU κ μM hπ A L g y = ρ(Φ_{g,y}) ∘ A_M`, with `ρ(Φ)` the integrated
  action `Hecke.integratedAction μM ρ` of a test function on `M`.
- `kappaKernelOperator_mul`: `ρ(Φ_{p g, y}) A_M = δ_P(p_M)^{1/2} ρ(p_M) ρ(Φ_{g,y}) A_M`
  (`Hecke.integratedAction_leftTranslate`).
- `kappaCompactSum B μU κ μM hπ A μK L f g = ∑_{x ∈ K/K'} c ρ(Φ_{g, rep x}) A_M f(x)`, with
  `c = μK(K')` the mass of the level (`K'` as a subgroup of `K`, `Level.inner`), for
  `f : K/K' → ⊗ V_i`.
- `kappaCompactSum_mul_left` and `kappaCompactSum_mul_right`: as a function of `g` it transforms
  on the left under the parabolic like the induced representation and is right invariant under
  `K'`; so `kappaCompactOperator` (built with `Induction.smoothFunctionOf`) is a linear map from
  `K/K' → ⊗ V_i` to the smooth induced functions, and
  `kappaCompactOperator_mem_fixedVectors`: its values are fixed by `K'`.

## The kernel formula

`continuous_kappaDet`: `g ↦ κ(det g)` is continuous on `G`.

`eval_integratedAction_inducedKappaIntertwiner`: let `μG`, `μM`, `μU` be Haar measures giving
volume one to `K`, `M(𝒪_F)` and `U ∩ K`, `μK` the Haar probability on `K`, `L` a level of `φ`
on which `κ ∘ det` is trivial, and `ξ` a smooth induced function fixed by `K'`. Then for every
`g ∈ G`

`(i(π)(φ) A ξ)(g) = ∑_{x ∈ K/K'} c ρ(Φ_{g, rep x}) A_M ξ(rep x)`,

the right side being `kappaCompactSum ... L (x ↦ ξ(rep x)) g`. The proof compares both sides
after applying an arbitrary linear form `Λ` on `⊗ V_i` (`Module.eval_apply_injective`); write
`ℓ = Λ ∘ A_M` and `χ(h) = κ(det h)`.

1. `Hecke.integratedAction_dual` gives `Λ((i(π)(φ) A ξ)(g)) = ∫_G φ(h) Λ(χ(g h) A_M ξ(g h)) dh`.
2. Left invariance of `μG` (`integral_mul_left_eq_self`) turns this into
   `∫_G φ(g⁻¹ h) χ(h) ℓ(ξ(h)) dh`; the integrand is continuous (`continuous_kappaDet` and local
   constancy of `ξ`, `isLocallyConstant_eval`).
3. The Iwasawa decomposition `dg = dm du dk` (`iwasawa_measure_eq`) gives an integral over
   `(M × U) × K` of the function at `m u k`. The integrand vanishes unless `(m, u)` lies in the
   compact set of `exists_isCompact_iwasawa_preimage`, so it is integrable.
4. At `h = m u k`: covariance of `ξ` (`normalizedProductInduced_covariant`) gives
   `ξ(m u k) = δ_P(m)^{1/2} ρ(m) ξ(k)`; `det(m u) = ∏_i det m_i`
   (`determinant_parabolic` of `Langlands.Classification.CuspidalProductContragredient`, as
   `det u = 1`) gives `χ(m u k) = ∏_i κ(det m_i) · χ(k)`; and the `κ`-intertwining of `A_M`
   (`blockTensor_leviTensorOperator`) gives
   `ρ(m) A_M = ∏_i κ(det m_i) · A_M ρ(m)`. Together the integrand becomes
   `φ(g⁻¹ m u k) χ(k) δ_P(m)^{1/2} Λ(ρ(m) A_M ξ(k))`: the factors `κ(det m_i)` cancel.
5. Fubini (`integral_prod_symm`, then `integral_prod`) integrates over `M × U` first; for fixed
   `k ∈ K` the inner integral is `Λ(ρ(Φ_{g,k}) A_M ξ(k))` by `Hecke.integratedAction_dual`
   for `ρ`, `kappaKernelTest_apply` and `kernelValue_one`.
6. The function `k ↦ Λ(ρ(Φ_{g,k}) A_M ξ(k))` is right invariant under `K'`
   (`kappaKernelTest_mul_right_right` and the `K'`-invariance of `ξ`), so its integral over `K`
   is the finite sum `∑_x c Λ(ρ(Φ_{g, rep x}) A_M ξ(rep x))`
   (`integral_eq_sum_quotient_out`).

## The diagonal sum

`sum_kappaKernelTest_diag`: for a level `L` on which `κ ∘ det` is trivial and `m ∈ M`,

`∑_{x ∈ K/K'} c Φ_{rep x, rep x}(m) = δ_P(m)^{1/2} ∫_U ∫_K φ(k⁻¹ m u k) κ(det k) dk du`.

The function `k ↦ Φ_{k,k}(m)` on `K` is invariant under right multiplication by `K'`
(`kappaKernelTest_mul_right_left` and `kappaKernelTest_mul_right_right`), so the sum is
`∫_K Φ_{k,k}(m) dk` (`integral_eq_sum_quotient_out`), which is
`δ_P(m)^{1/2} ∫_K ∫_U φ(k⁻¹ m u k) κ(det k) du dk`. The integrand on `K × U` is continuous and
vanishes outside `K × {u : u ∈ m⁻¹ k C k⁻¹ for some k ∈ K}` with `C` the support of `φ`, a
compact set (`U` is closed in `G`), so the integrals over `K` and `U` may be exchanged
(`integral_integral_swap`).
