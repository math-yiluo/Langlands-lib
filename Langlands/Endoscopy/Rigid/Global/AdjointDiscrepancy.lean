import Langlands.Endoscopy.Rigid.Global.TwistCompletion
import Langlands.GroupScheme.Adjoint.Quotient

/-! # The adjoint cocycle of an inner isomorphism

The ordinary cocycle used in Kaletha, *Global rigid inner forms*, §4.3 is
obtained directly from the geometric inner condition on a representative.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H Q : GroupScheme (Spec (CommRingCat.of F))}
  {ψ : LocalGroupIso G H (pointTest F K)} {σ τ : K ≃ₐ[F] K}
  {x y : G.affinePoints (CommAlgCat.of F K)}

local notation "A" => CommAlgCat.of F K

/-- Each Galois discrepancy is inner. The conjugators need not be a cocycle. -/
def IsGeometricInner (ψ : LocalGroupIso G H (pointTest F K)) : Prop :=
  ∀ σ, ∃ x, TwistDiscrepancy ψ σ x

theorem TwistDiscrepancy.smul_apply (h : TwistDiscrepancy ψ σ x) (g : G.affinePoints A) :
    σ • isoPoints ψ g = isoPoints ψ (x * (σ • g) * x⁻¹) := by
  rw [← h (σ • g), inv_smul_smul, MulEquiv.apply_symm_apply]

theorem TwistDiscrepancy.mul (h : TwistDiscrepancy ψ σ x) (k : TwistDiscrepancy ψ τ y) :
    TwistDiscrepancy ψ (σ * τ) (x * σ • y) := by
  intro g
  rw [mul_smul, k.smul_apply, h.smul_apply, MulEquiv.symm_apply_apply,
    smul_mul', smul_mul', smul_inv', ← mul_smul, smul_inv_smul]
  group

variable {p : G ⟶ Q} (hp : IsAdjointQuotient p)

include hp in
/-- All geometric conjugators of one discrepancy have the same adjoint image. -/
theorem TwistDiscrepancy.adjoint_eq [IsAlgClosed K] [IsSeparated H.X.hom]
    (h : TwistDiscrepancy ψ σ x) (k : TwistDiscrepancy ψ σ y) :
    G.affinePointsTarget p A x = G.affinePointsTarget p A y := by
  have := hp.isConnectedReductive.smooth
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
  apply (hp.mem_center_iff_comp_eq_one (pointTest F K) _).mp
  intro T a g
  rw [MonObj.comp_mul, GrpObj.comp_inv]
  have he := (ψ.toFun a).injective ((h.onTest a g).symm.trans (k.onTest a g))
  change (a ≫ x)⁻¹ * (a ≫ y) * g = g * ((a ≫ x)⁻¹ * (a ≫ y))
  calc
    _ = (a ≫ x)⁻¹ * ((a ≫ y) * g * (a ≫ y)⁻¹) * (a ≫ y) := by group
    _ = _ := by rw [← he]; group

include hp in
/-- Conversely the adjoint image determines the conjugation on geometric points. -/
theorem TwistDiscrepancy.of_adjoint_eq (h : TwistDiscrepancy ψ σ x)
    (he : G.affinePointsTarget p A x = G.affinePointsTarget p A y) :
    TwistDiscrepancy ψ σ y := by
  have hxy : G.affinePointsTarget p A (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hz := (hp.mem_center_iff_comp_eq_one (pointTest F K) (x⁻¹ * y)).mpr hxy
  intro g
  have hcg := hz _ (𝟙 _) g
  rw [Category.id_comp] at hcg
  rw [h g]
  calc
    _ = x * (g * (x⁻¹ * y)) * y⁻¹ := by group
    _ = _ := by rw [← hcg.eq]; group

namespace IsGeometricInner

variable [IsAlgClosed K] [IsSeparated H.X.hom] (h : IsGeometricInner ψ)

/-- The ordinary adjoint cocycle for the specified representative `ψ`. -/
def adjointCocycle : Cocycle (K ≃ₐ[F] K) (Q.affinePoints A) :=
  ⟨fun σ => G.affinePointsTarget p A (h σ).choose, fun σ τ => by
    rw [← affinePointsTarget_smul p, ← map_mul]
    exact TwistDiscrepancy.adjoint_eq hp (h (σ * τ)).choose_spec
      ((h σ).choose_spec.mul (h τ).choose_spec)⟩

/-- The cocycle characterizes the discrepancy for all geometric lifts. -/
theorem adjointCocycle_eq_iff : (h.adjointCocycle hp).val σ = G.affinePointsTarget p A x ↔
    TwistDiscrepancy ψ σ x :=
  ⟨TwistDiscrepancy.of_adjoint_eq hp (h σ).choose_spec,
    TwistDiscrepancy.adjoint_eq hp (h σ).choose_spec⟩

end IsGeometricInner

end Langlands.Endoscopy.Rigid.Global
