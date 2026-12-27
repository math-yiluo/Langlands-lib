import Langlands.Stabilization.Geometric.UnipotentProducts
import Langlands.Stabilization.Geometric.UnipotentLevel

/-! Return on the identity part using only the product coordinates seen there. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v w r t

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

variable (Y : A.Enlargement S) {E : Type t} [AddCommGroup E] [Module ℂ E]

theorem functional_contract (q : A.ζ.Part S) (r : A.Z.unramifiedClasses A.V S → ℂ)
    (b : A.D.Γ → E) (d : Y.D.U q) (l : E →ₗ[ℂ] ℂ) :
    l (Y.contract q r b d) = Y.contract q r (fun μ => l (b μ)) d := by
  simp only [contract, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]

theorem functional_rows (q : A.ζ.Part S) (hq : A.ζ.IsUnipotentPart S q)
    (hC : Y.C.EllipticInputs) (hY : Y.IdentityProducts)
    (r : A.Z.unramifiedClasses A.V S → ℂ) (b : A.D.Γ → E)
    (hb : ∀ μ, b μ ≠ 0 → μ ∈ A.D.Γunip) (l : E →ₗ[ℂ] ℂ) :
    l (Y.contract q r b (Y.C.ellipticVector q)) = ∑ᶠ μ, l (b μ) * Y.row r μ := by
  rw [Y.functional_contract, Y.contract_ellipticVector q hq hC hY _ _
    (fun μ h => hb μ (fun e => h (by rw [e,map_zero])))]
  exact finsum_congr fun μ => mul_comm _ _

end CoefficientCase.Enlargement

namespace OrbitalLevis.Level.IdentityParts

variable {L : OrbitalLevis A} {X : L.Level S} {p : A.ζ.Part A.V} (Q : X.IdentityParts p)

/-- Contract the enlarged elliptic vectors against the unit at the top
and against the weighted unramified integrals on the proper Levis. -/
def contracted (W : L.WeylOrders) : A.D.U p :=
  X.full.contract Q.full (X.full.P.unramifiedOrbital X.unit) (A.projectΓ p)
    (X.full.C.ellipticVector Q.full) +
    ∑ᶠ i, W.ratio i • (X.sub i).contract (Q.sub i) (X.r i)
      (fun μ => (L.levi i).indΓ μ p) ((X.sub i).C.ellipticVector (Q.sub i))

theorem coord_contracted (W : L.WeylOrders) (hp : A.ζ.IsUnipotentPart A.V p)
    (he : X.full.C.EllipticInputs) (hs : ∀ i, (X.sub i).C.EllipticInputs)
    (j : A.D.gamma p) :
    (A.D.A p).repr (Q.contracted W) j = X.fullRow ⟨p,j⟩ + X.properRow W ⟨p,j⟩ := by
  let := L.finite
  let := Fintype.ofFinite L.Index
  let l := (A.D.A p).coord j
  change l (Q.contracted W) = _
  rw [contracted, map_add, finsum_eq_sum_of_fintype, map_sum,
    X.full.functional_rows Q.full Q.full_unip he Q.full_products _ _ (A.projectΓ_mem_unip p hp)]
  congr 1
  · rw [finsum_eq_single _ (⟨p,j⟩ : A.D.Γ)]
    · rw [CoefficientCase.projectΓ_same]
      simp only [l, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul]
      rfl
    rintro ⟨a,k⟩ hn
    by_cases h : a = p
    · subst a
      have hk : k ≠ j := by rintro rfl; exact hn rfl
      rw [CoefficientCase.projectΓ_same]
      simp [l, Module.Basis.coord_apply, hk]
    · simp [CoefficientCase.projectΓ,h]
  · rw [properRow,finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, (X.sub i).functional_rows _ (Q.sub_unip i) (hs i)
      (Q.sub_products i) _ _ (Q.induction i)]
    rfl

theorem eq_contracted (W : L.WeylOrders) (hp : A.ζ.IsUnipotentPart A.V p)
    (he : X.full.C.EllipticInputs) (hs : ∀ i, (X.sub i).C.EllipticInputs)
    (hrow : ∀ γ ∈ A.D.Γunip, X.UnipotentFormulaAt W γ) :
    A.C.ellipticVector p = Q.contracted W := by
  apply (A.D.A p).repr.injective
  rw [CoefficientFamilies.ellipticVector,LinearEquiv.apply_symm_apply]
  ext j
  rw [Q.coord_contracted W hp he hs]
  exact (hrow ⟨p,j⟩ ((A.D.mem_Γunip_iff_part _).mpr hp)).2.2

theorem contracted_eq_products [Fintype L.Index] (W : L.WeylOrders)
    (hprod : X.full.ProductLaws Q.full ∧ ∀ i, (X.sub i).ProductLaws (Q.sub i)) :
    Q.contracted W = ∑ x : Q.Term, (Q.weight W x * Q.coeff x * Q.integral x) • Q.image x := by
  rw [contracted, Fintype.sum_sum_type, Fintype.sum_sigma,
    finsum_eq_sum_of_fintype, X.full.contract_eq_products hprod.1]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    rw [X.full.transferredIntegral_unit]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [(X.sub i).contract_eq_products (hprod.2 i), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [weight, coeff, integral, image, ← mul_smul, mul_assoc]
    rfl

end OrbitalLevis.Level.IdentityParts
end Langlands.Stabilization.Geometric
