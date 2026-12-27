import Langlands.Endoscopy.Weighted.DiagonalIntegralLift
import Langlands.Endoscopy.Weighted.DiagonalDilation

/-! # The finite toral lift on the affine chart at infinity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
open Nonstandard Ngo InvariantCoordinates MvPolynomial
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "A" => B.twist.P.rationalPatch false
local notation "j₀" => B.twist.P.otherChart (by decide : false ≠ true) E

/-- Embed the chart at infinity in the same splitting field as the first chart. -/
scoped instance infinityChart : Algebra A U.T := ((algebraMap E U.T).comp j₀).toAlgebra

scoped instance infinityConstants : IsScalarTower B.k A U.T := by
  apply IsScalarTower.of_algebraMap_eq
  intro c
  change algebraMap B.k U.T c = algebraMap E U.T (j₀ (algebraMap B.k A c))
  rw [DiagonalPencil.otherChart_constant, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- Change the trivialization of the twist by the inverse transition factor. -/
def infinityVector (m : ℕ) : ToralPoint D U.T :=
  algebraMap E U.T (B.twist.P.dilationFactor E m)⁻¹ • U.lift.vector

theorem infinityVector_action (m : ℕ) (τ : Gal(U.T/E)) (χ : D.X) :
    U.infinityVector m ((U.coverWeyl τ).val χ) = τ (U.infinityVector m χ) := by
  simp only [infinityVector, LinearMap.smul_apply, smul_eq_mul, map_mul, τ.commutes]
  exact congrArg (_ * ·) (U.lift.descent.evaluate (τ.restrictScalars F) χ)

variable {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} {J : B.Jet Z N}
    (hx : J.Sections m x)

include hx in
theorem infinityVector_image : R.endoscopicChart.point B.k (U.infinityVector m) =
    B.twist.P.genericPoint false U.T B.data.T x := by
  have h := B.twist.P.genericPoint_dilation E U.T B.data.T (x := x) (m := m) hx.section_mem
  rw [infinityVector, map_inv₀, R.endoscopicChart.point_smul B.data.T, U.lift.image, h]
  exact dilatePoint_inv _ ((map_ne_zero_iff _ (algebraMap E U.T).injective).mpr
    (B.twist.P.dilationFactor_ne_zero E m)) _

include hx in
theorem infinityVector_isIntegral (χ : D.X) : IsIntegral A (U.infinityVector m χ) := by
  let y := fun i => B.twist.P.sectionComponent false (x i)
  let b : toralInvariants B.k R.endoscopicDatum →ₐ[B.k] A :=
    (aeval y).comp B.data.T.equiv.symm.toAlgHom
  have hb (i) : b (B.data.T.equiv (X i)) = y i := by simp [b]
  have hX : R.endoscopicChart.point B.k (U.infinityVector m) =
      (IsScalarTower.toAlgHom B.k A U.T).comp b := by
    rw [U.infinityVector_image hx]
    apply point_ext B.data.T
    intro i
    rw [B.twist.P.genericPoint_generator, AlgHom.comp_apply, hb]
    rfl
  have h := LeviQuotientChart.lift_isIntegral hX
    (toralLinear B.k (R.endoscopicChart.weight χ))
  rwa [LeviQuotientChart.lift_linear] at h

/-- Integral character evaluations in the trivialization at infinity. -/
def infinityIntegral : D.X →+ integralClosure A U.T where
  toFun χ := ⟨U.infinityVector m χ, U.infinityVector_isIntegral hx χ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' χ ψ := Subtype.ext (map_add _ χ ψ)

@[simp] theorem infinityIntegral_coe (χ : D.X) :
    (U.infinityIntegral hx χ : U.T) = U.infinityVector m χ := rfl

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.FiniteLift
