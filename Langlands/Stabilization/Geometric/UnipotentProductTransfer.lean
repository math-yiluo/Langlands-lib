import Langlands.Stabilization.Geometric.UnipotentContraction

/-! # Transfer of an individual product in the contracted distribution -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {E : Type t} [AddCommGroup E] [Module ℂ E]

namespace CoefficientCase

/-- Send the ordinary transfer row of `δ` through the map on basis vectors `b`. -/
def transferImage (A : CoefficientCase.{u,v,w,r} F) (b : A.D.Γ → E) (δ : A.D.ΔE) : E :=
  (A.D.transfer δ).sum fun μ c => c • b μ

theorem transferImage_projectΓ (p : A.ζ.Part A.V) (j : A.D.delta p) :
    A.transferImage (A.projectΓ p) ⟨p, j⟩ = A.D.B p j := by
  rw [transferImage, DistributionBasis.transfer, Finsupp.sum_embDomain]
  change ((A.D.A p).repr (A.D.B p j)).sum (fun i c => c • A.projectΓ p ⟨p, i⟩) = _
  simp only [projectΓ_same]
  exact (A.D.A p).linearCombination_repr (A.D.B p j)

theorem transferImage_projectΓ_of_ne (p q : A.ζ.Part A.V) (h : q ≠ p) (j : A.D.delta q) :
    A.transferImage (A.projectΓ p) ⟨q, j⟩ = 0 := by
  rw [transferImage, DistributionBasis.transfer, Finsupp.sum_embDomain]
  change ((A.D.A q).repr (A.D.B q j)).sum (fun i c => c • A.projectΓ p ⟨q, i⟩) = _
  simp [Finsupp.sum, projectΓ, h]

namespace Enlargement

variable [DecidableEq (Place F)] {S : Finset (Place F)} (Y : A.Enlargement S)

/-- The transfer-factor sum (8.1) at the new places. -/
def transferredIntegral (r : A.Z.unramifiedClasses A.V S → ℂ) (l : Y.I.Stable) : ℂ :=
  (Y.I.transferRow l).sum fun k c => c * r k

theorem transferredIntegral_unit (u : Y.P.tests) (l : Y.I.Stable) :
    Y.transferredIntegral (Y.P.unramifiedOrbital u) l = Y.I.stableUnramifiedOrbital u l :=
  (Y.I.transfer_law l u).symm

/-- Multiplicativity of normalized transfer factors for products, restricted to
ordinary product entries of the row. -/
def ProductTransfer : Prop :=
  ∀ δ l μ k, Y.D.transfer (Y.I.productE δ l) (Y.I.product μ k) =
    A.D.transfer δ μ * Y.I.transferRow l k

theorem productCoordinates_basis (q : A.ζ.Part S) (j : Y.D.delta q) (μ : A.D.Γ)
    (k : A.Z.unramifiedClasses A.V S) :
    Y.productCoordinates q (Y.D.B q j) (μ,k) = Y.D.transfer ⟨q, j⟩ (Y.I.product μ k) := by
  rw [DistributionBasis.transfer, Finsupp.embDomain_eq_mapDomain]
  rfl

/-- Non-product terms with no ordinary product entries give zero. -/
theorem contract_eq_zero_of_vanish (q : A.ζ.Part S) (j : Y.D.delta q)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E)
    (h : ∀ μ k, Y.D.transfer ⟨q, j⟩ (Y.I.product μ k) = 0) :
    Y.contract q r b (Y.D.B q j) = 0 := by
  rw [contract_apply]
  simp [productCoordinates_basis, h]

/-- The contracted distribution of a product factors into its transferred
integral at the new places and the image of the old transfer row. -/
theorem contract_product (hY : Y.ProductTransfer) (q : A.ζ.Part S) (j : Y.D.delta q)
    (δ : A.D.ΔE) (l : Y.I.Stable) (h : Y.I.productE δ l = ⟨q, j⟩)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E) :
    Y.contract q r b (Y.D.B q j) = Y.transferredIntegral r l • A.transferImage b δ := by
  rw [contract_apply]
  have hs : (∑ᶠ k, Y.I.transferRow l k * r k) = Y.transferredIntegral r l := by
    apply finsum_eq_sum_of_support_subset _ (s := (Y.I.transferRow l).support)
    intro k hk
    exact Finsupp.mem_support_iff.mpr fun he => hk (by simp [he])
  have ht : (∑ᶠ μ, A.D.transfer δ μ • b μ) = A.transferImage b δ := by
    apply finsum_eq_sum_of_support_subset _ (s := (A.D.transfer δ).support)
    intro μ hμ
    exact Finsupp.mem_support_iff.mpr fun he => hμ (by simp [he])
  rw [← ht, smul_finsum, ← hs]
  apply finsum_congr
  intro μ
  rw [finsum_smul]
  apply finsum_congr
  intro k
  rw [Y.productCoordinates_basis, ← h, hY, mul_assoc, mul_comm (A.D.transfer δ μ), mul_smul]

end Enlargement
end CoefficientCase

theorem LeviInduction.transferImage_indΓ (I : LeviInduction A) (p : A.ζ.Part A.V)
    (δ : I.M.D.ΔE) : I.M.transferImage (fun μ => I.indΓ μ p) δ = I.indΔ δ p := rfl

end Langlands.Stabilization.Geometric
