# Restriction to `u` of rigid classes of the norm-one torus

Module: `Langlands.Endoscopy.Rigid.SL2PairingLifts`, namespace `Langlands.Endoscopy.Rigid`.

Let `[Z → S]` be an object of Kaletha's category `𝒯` (`X : TorusObject F`, `X.IsValid K`) with
`e : S ≅ E¹` for a quadratic extension `E/F` embedded in `K` by `τ`, let `iotaT` be a family with
`IsKalethaTorusFamily`, `z` a rigid cocycle, and `ȳ ∈ X_*(S̄)` a representative of
`ι⁻¹[z] ∈ Ȳ_{+,tor}`. The `lifts` field of `IsKalethaTorusFamily` (T. Kaletha, *Rigid inner forms
of real and p-adic groups*, Ann. of Math. 184 (2016), §4, the construction of the isomorphism of
Theorem 4.8 at a level `(E/F, n)`), applied at the level `(Gal(K/τ(E)), n)`, describes the
restriction `res_u z` of `z` to `u`. Used by `Langlands.Endoscopy.Rigid.SL2FactorProof`.

## Declarations

- `normOne_torusAction_bar`: if `n ȳ ∈ q_* X_*(S)` with `n ≠ 0`, then `σ` fixes `ȳ` when
  `σ ∈ quadraticSubgroup h₂ τ` and negates it otherwise (`torusAction_eq_of_zsmul_mem_range`
  with the signs of `normOne_torusAction`).
- `exists_restrictCocycle_quadratic`: there are `n ≥ 1`, `ψ : u_{E/F,n} → S(K)` and
  `λ ∈ X_*(S)` with `res_u z = ψ ∘ (u → u_{E/F,n})`, `q_* λ = n ȳ` and `ψ(δ_e(x)) = λ(x)` for
  `x ∈ μ_n`. Proof: `n` comes from `exists_pnat_smul_mem_range`; the hypotheses of `lifts` at
  the level `⟨quadraticSubgroup h₂ τ, n⟩` are that `Gal(K/τ(E))` fixes `ȳ`
  (`normOne_torusAction_bar`) and that the sum of the translates of `ȳ` over
  `Gal(τ(E)/F)` vanishes (`sum_quot_torusAction_eq_zero` with `quadraticSubgroup_index`); its
  `CorrespondsAt` conclusion gives `ψ` and `λ`.
- `exists_latticeMap_eq_of_restrictCocycle_eq_one`: if `res_u z = 1` and the projections
  `u → u_{E/F,n}` are surjective, then `ȳ ∈ q_* X_*(S)`. Indeed `ψ = 1`, so `λ(μ_n) = 1`,
  `λ = n d` (`exists_zsmul_eq_of_cocharacterEval_eq_one`) and `n q_* d = n ȳ` gives
  `ȳ = q_* d` (`zsmul_cancel_of_isTorus`).
- `levelU_eq_one_of_order_eq_one`: at a level of order `1`, `u_{E/F,1}(K)` is trivial (its
  elements are maps into `μ_1 = 1`).
- `restrictCocycle_eq_one_of_latticeMap_eq`: conversely, if `ȳ = q_* d`, then `res_u z = 1`:
  `lifts` at the level `⟨quadraticSubgroup h₂ τ, 1⟩` factors `res_u z` through the trivial
  group `u_{E/F,1}`.
