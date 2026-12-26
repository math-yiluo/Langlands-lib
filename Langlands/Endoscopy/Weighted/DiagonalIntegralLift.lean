import Langlands.Endoscopy.Weighted.DiagonalLiftDegree
import Langlands.Endoscopy.Weighted.AuxiliarySpecialization

/-! # Integral toral coordinates over the diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

private def reducePoint {D : BasedDatum} {R L Δ : Type*} [CommRing R] [Field L] [Algebra R L]
    [Field Δ] (X : ToralPoint D L) (h : ∀ χ, IsIntegral R (X χ))
    (φ : integralClosure R L →+* Δ) : ToralPoint D Δ :=
  let f : D.X →+ integralClosure R L := {
    toFun := fun χ => ⟨X χ, h χ⟩
    map_zero' := Subtype.ext (map_zero X)
    map_add' := fun χ ψ => Subtype.ext (map_add X χ ψ) }
  (φ.toAddMonoidHom.comp f).toIntLinearMap

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]

variable [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]
    [IsScalarTower B.k (B.twist.P.rationalPatch true) L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)

local notation "A" => B.twist.P.rationalPatch true

/-- Each character is integral on the normalization of the first affine chart. -/
theorem vector_isIntegral (χ : D.X) : IsIntegral A (G.vector χ) := by
  let y := fun i => B.twist.P.sectionComponent true (x i)
  let b : toralInvariants B.k R.endoscopicDatum →ₐ[B.k] A :=
    (aeval y).comp B.data.T.equiv.symm.toAlgHom
  have hb (i) : b (B.data.T.equiv (X i)) = y i := by simp [b]
  have hX : R.endoscopicChart.point B.k G.vector = (IsScalarTower.toAlgHom B.k A L).comp b := by
    rw [G.image]
    apply point_ext B.data.T
    intro i
    rw [B.twist.P.genericPoint_generator, AlgHom.comp_apply, hb]
    rfl
  have h := LeviQuotientChart.lift_isIntegral hX
    (toralLinear B.k (R.endoscopicChart.weight χ))
  rwa [LeviQuotientChart.lift_linear] at h

/-- The same vector with values in the integral closure of the chart ring. -/
def integralVector (χ : D.X) : integralClosure A L :=
  ⟨G.vector χ, G.vector_isIntegral χ⟩

@[simp] theorem integralVector_coe (χ : D.X) : (G.integralVector χ : L) = G.vector χ := rfl

variable {Δ : Type*} [Field Δ] (φ : integralClosure (B.twist.P.rationalPatch true) L →+* Δ)

/-- Reduction of the lift along a homomorphism into a field. -/
def reduction : ToralPoint D Δ :=
  reducePoint G.vector G.vector_isIntegral φ

theorem specializes : G.vector.Specializes φ (G.reduction φ) :=
  fun χ => ⟨G.integralVector χ, rfl, rfl⟩

variable [IsScalarTower (B.twist.P.rationalPatch true) E L]

theorem integralVector_action (τ : Gal(L/E)) (χ : D.X) :
    G.integralVector (G.descent.action (τ.restrictScalars F) χ) = τ • G.integralVector χ :=
  Subtype.ext (G.descent.evaluate (τ.restrictScalars F) χ)

theorem reduction_action {τ : Gal(L/E)} (hτ : ∀ z, φ (τ • z) = φ z) (χ : D.X) :
    G.reduction φ (G.descent.action (τ.restrictScalars F) χ) = G.reduction φ χ :=
  (congrArg φ (G.integralVector_action τ χ)).trans (hτ _)

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
