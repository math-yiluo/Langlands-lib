import Langlands.Endoscopy.Data.SL2TopologicalDual

/-! # The auxiliary L-embedding for the quadratic endoscopic datum of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open Data.SL2EllipticTorus Parameter
open scoped Classical

variable {W : Type} [Group W] (U : Subgroup W) (hU : U.index = 2)

/-- Action on the two coordinates of the dual of the induced torus. -/
def inducedAction : W →* MulAut (ℂˣ × ℂˣ) where
  toFun w := if w ∈ U then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' u v := by
    have h := Subgroup.mul_mem_iff_of_index_two hU (a := u) (b := v)
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu,hv] at h ⊢ <;> simp [h]
    rfl

abbrev AuxiliaryLGroup := SemidirectProduct (ℂˣ × ℂˣ) W (inducedAction U hU)

/-- Dual of `y ↦ y / bar y` in the coordinates indexed by the two embeddings. -/
def dualHilbert : ℂˣ →* ℂˣ × ℂˣ := (MonoidHom.id ℂˣ).prod (MonoidHom.id ℂˣ)⁻¹

variable [TopologicalSpace W]

abbrev auxiliaryTopology : TopologicalSpace (AuxiliaryLGroup U hU) :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

attribute [local instance] auxiliaryTopology

/-- The normalized continuous Weil cocycles on the auxiliary dual. -/
def IsAuxiliaryCocycle (r : W → ℂˣ × ℂˣ) : Prop :=
  Continuous r ∧ r 1 = 1 ∧ ∀ w v, r (w * v) = r w * inducedAction U hU w (r v)

/-- The coordinate formula on every element of the matrix extension. -/
def IsAuxiliaryEmbedding (r : W → ℂˣ × ℂˣ)
    (j : endoscopicGroup U hU →ₜ* AuxiliaryLGroup U hU) : Prop :=
  Function.Injective j ∧ ∀ (g : endoscopicGroup U hU) (z : ℂˣ),
    g.val.1 = torus z * weylHom U hU g.val.2 →
    j g = ⟨dualHilbert z * r g.val.2, g.val.2⟩

/-- The pinning splitting admits an auxiliary embedding with trivial cochain,
and one for every continuous twist. The inverse first coordinate on the
stabilizer is a continuous character, invariant under dual conjugation. -/
def AuxiliaryStatement : Prop :=
  ∀ (F E K : Type) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
    [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K] [IsSepClosed K]
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
    (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →ₜ* (K ≃ₐ[F] K)) (hq : DenseRange q),
    let U := weilStabilizer τ q
    let hU := (weilStabilizer_index τ q hq).trans h₂
    let D := quadraticDatum τ q hq h₂
    IsAuxiliaryCocycle U hU 1 ∧
    ∀ r : W → ℂˣ × ℂˣ, IsAuxiliaryCocycle U hU r →
      (∃! j : D.group →ₜ* AuxiliaryLGroup U hU, IsAuxiliaryEmbedding U hU r j) ∧
      ∃ ρ : U →ₜ* ℂˣ, (∀ u : U, ρ u = (r u.val).1⁻¹) ∧
        ∀ (a : ℂˣ × ℂˣ) (u : U),
          (a * r u.val * inducedAction U hU u.val a⁻¹).1⁻¹ = ρ u

end Langlands.Endoscopy.Cover.EndoscopicSL2
