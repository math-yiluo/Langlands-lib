import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Group

/-! # Crossed homomorphisms into coinduced modules

A crossed homomorphism `z : G → X` which is trivial on a subgroup `U` of finite
index acting trivially on `X` is principal as soon as `X` admits an endomorphism
`π` recovering every element as `∏_θ r_θ • π (r_θ⁻¹ • x)` over chosen coset
representatives `r_θ` of `G ⧸ U`. This is the explicit form of the vanishing of
`H¹` of a coinduced module (Shapiro's lemma for the trivial subgroup), with an explicit
witness.
-/

namespace Langlands.Endoscopy.Rigid.Global

variable {G X : Type*} [Group G] [CommGroup X] [MulDistribMulAction G X]

private theorem out_inv_mul_mem (U : Subgroup G) (g : G) (θ : G ⧸ U) :
    ((g • θ).out)⁻¹ * (g * θ.out) ∈ U := by
  rw [← QuotientGroup.eq]
  change ((g • θ).out : G ⧸ U) = g • (θ.out : G ⧸ U)
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq']

/-- Explicit vanishing of `H¹` for a coinduced module of a finite quotient. -/
theorem exists_coboundary_of_coinduced (U : Subgroup G) [Fintype (G ⧸ U)]
    (hU : ∀ u ∈ U, ∀ x : X, u • x = x) (z : G → X)
    (hz : ∀ σ τ, z (σ * τ) = z σ * σ • z τ) (hzU : ∀ u ∈ U, z u = 1)
    (π : X →* X)
    (hπ : ∀ x : X, ∏ θ : G ⧸ U, θ.out • π (θ.out⁻¹ • x) = x) :
    ∃ q : X, ∀ σ, z σ = q⁻¹ * σ • q := by
  let r : G ⧸ U → G := fun θ => θ.out
  -- translating a representative changes it by an element of `U`
  have hsmul (g : G) (θ : G ⧸ U) (y : X) : (g * r θ) • y = r (g • θ) • y := by
    have hu := out_inv_mul_mem U g θ
    have : g * r θ = r (g • θ) * ((r (g • θ))⁻¹ * (g * r θ)) := by group
    rw [this, mul_smul, hU _ hu]
  have hz1 : z 1 = 1 := by
    have h := hz 1 1
    rw [one_mul, one_smul] at h
    exact left_eq_mul.mp h
  have hzU' (u w : G) (hu : u ∈ U) : z (u * w) = z w := by
    rw [hz, hzU u hu, one_mul, hU u hu]
  have hzr (g : G) (θ : G ⧸ U) : z (r (g⁻¹ • θ))⁻¹ = z ((r θ)⁻¹ * g) := by
    have hu := out_inv_mul_mem U g⁻¹ θ
    set u := (r (g⁻¹ • θ))⁻¹ * (g⁻¹ * r θ) with hu_def
    have : (r θ)⁻¹ * g = u⁻¹ * (r (g⁻¹ • θ))⁻¹ := by rw [hu_def]; group
    rw [this, hzU' _ _ (U.inv_mem hu)]
  refine ⟨∏ θ : G ⧸ U, r θ • π (z (r θ)⁻¹), fun σ => ?_⟩
  have key : σ • ∏ θ : G ⧸ U, r θ • π (z (r θ)⁻¹) =
      (∏ θ : G ⧸ U, r θ • π (z (r θ)⁻¹)) * z σ := by
    rw [Finset.smul_prod']
    simp_rw [← mul_smul, hsmul]
    calc ∏ θ : G ⧸ U, r (σ • θ) • π (z (r θ)⁻¹)
        = ∏ θ : G ⧸ U, r (σ • (σ⁻¹ • θ)) • π (z (r (σ⁻¹ • θ))⁻¹) :=
          (Equiv.prod_comp (MulAction.toPerm σ⁻¹ : Equiv.Perm (G ⧸ U))
            (fun θ => r (σ • θ) • π (z (r θ)⁻¹))).symm
      _ = ∏ θ : G ⧸ U, r θ • π (z ((r θ)⁻¹ * σ)) := by
          refine Finset.prod_congr rfl fun θ _ => ?_
          rw [smul_inv_smul, ← hzr σ θ]
      _ = (∏ θ : G ⧸ U, r θ • π (z (r θ)⁻¹)) * z σ := by
          simp_rw [hz, map_mul, smul_mul', Finset.prod_mul_distrib]
          rw [hπ]
  rw [key, inv_mul_cancel_left]

end Langlands.Endoscopy.Rigid.Global
