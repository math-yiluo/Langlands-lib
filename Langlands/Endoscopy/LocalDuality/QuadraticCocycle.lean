import Langlands.Endoscopy.LocalDuality.QuadraticBoundary
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # A geometric cocycle for the quadratic connecting map -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy Opposite
open ClassFieldTheory.Global.TensorUnitShapiro Langlands.Algebra
open scoped _root_.CategoryTheory.MonObj Classical _root_.Topology

universe u

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K) (t : Fˣ)

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "T" => WeilGm.normOne A E
local notation "inc" => affinePointsTarget T (WeilGm.normOneι A E) R
local notation "units" => WeilGm.affineUnitsEquiv A E R
local notation "l" => quadraticNormLift F E K τ t

include h₂ in
private theorem lift_ratio_norm (σ : K ≃ₐ[F] K) :
    tensorNormUnits F E K (units ((l)⁻¹ * (σ • l))) = 1 := by
  have hσ : units (σ • l) = tensorAction F E K σ (units (l)) :=
    WeilGm.affineUnitsEquiv_naturality A E (CommAlgCat.ofHom σ.toAlgHom) _
  rw [map_mul, map_inv, hσ, map_mul, map_inv, tensorNormUnits_action,
    quadraticNormLift_norm F E K h₂ τ]
  have he : σ • Units.map (algebraMap F K).toMonoidHom t =
      Units.map (algebraMap F K).toMonoidHom t := Units.ext (σ.commutes t)
  rw [he, inv_mul_cancel]

omit [IsSepClosure F K] in
theorem normOne_inclusion_injective : Function.Injective (inc) := by
  intro x y h
  apply (kernelPointsEquiv (WeilGm.norm A E) _).injective
  exact Subtype.ext h

/-- The ratio of a conjugate of the quadratic lift to the lift itself,
viewed as a point in the kernel of the norm. -/
def quadraticBoundaryPoint (σ : K ≃ₐ[F] K) : affinePoints (T) R :=
  (kernelPointsEquiv (WeilGm.norm A E) ((algSpec A).obj (op R))).symm
    ⟨(l)⁻¹ * (σ • l), by
      change ((l)⁻¹ * (σ • l)) ≫ (WeilGm.norm A E).hom.hom = 1
      apply (Gm.affinePointsEquiv ((algSpec A).obj (op R)).hom).injective
      rw [WeilGm.norm_affineUnits (F := F) (B := E) R, map_one]
      exact lift_ratio_norm F E K h₂ τ t σ⟩

local notation "b" => quadraticBoundaryPoint F E K h₂ τ t

theorem quadraticBoundaryPoint_inclusion (σ : K ≃ₐ[F] K) :
    inc (b σ) = (l)⁻¹ * (σ • l) := by
  change (kernelPointsEquiv (WeilGm.norm A E) _ (b σ)).val = _
  rw [quadraticBoundaryPoint, MulEquiv.apply_symm_apply]

/-- A representative on the norm-one torus of the connecting class of `t`. -/
def quadraticBoundaryCocycle : Cocycle (K ≃ₐ[F] K) (affinePoints (T) R) :=
  ⟨b, fun σ ρ => by
    apply normOne_inclusion_injective F E K
    have he : inc (σ • b ρ) = σ • inc (b ρ) := by
      change (_ ≫ b ρ) ≫ (WeilGm.normOneι A E).hom.hom = _ ≫ b ρ ≫ _
      rw [Category.assoc]
    rw [map_mul, he, quadraticBoundaryPoint_inclusion, quadraticBoundaryPoint_inclusion,
      quadraticBoundaryPoint_inclusion, smul_mul', smul_inv', mul_smul]
    group⟩

local notation "z" => quadraticBoundaryCocycle F E K h₂ τ t

theorem quadraticBoundaryCocycle_coordinate (σ : K ≃ₐ[F] K) :
    splitWeilPoint F E K τ (inc ((z).val σ)) τ =
      if σ.symm.toAlgHom.comp τ = τ then 1 else Units.map (algebraMap F K).toMonoidHom t := by
  change splitWeilPoint F E K τ (inc (b σ)) τ = _
  rw [quadraticBoundaryPoint_inclusion, quadraticNormLift_boundary]

theorem quadraticBoundaryCocycle_lc : IsLocallyConstant (z).val := by
  have : FiniteDimensional F τ.fieldRange := τ.equivFieldRange.toLinearEquiv.finiteDimensional
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have ho := τ.fieldRange.fixingSubgroup_isOpen.preimage
    (show Continuous (fun ρ : K ≃ₐ[F] K => σ * ρ⁻¹) from continuous_const.mul continuous_inv)
  have hσ : σ ∈ (fun ρ : K ≃ₐ[F] K => σ * ρ⁻¹) ⁻¹'
      (τ.fieldRange.fixingSubgroup : Set (K ≃ₐ[F] K)) := by simp
  filter_upwards [ho.mem_nhds hσ] with ρ hρ
  have he : ρ.symm.toAlgHom.comp τ = σ.symm.toAlgHom.comp τ := by
    exact AlgHom.ext fun x => σ.eq_symm_apply.mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ (τ x) ⟨x, rfl⟩)
  apply normOne_inclusion_injective F E K
  apply splitWeilPoint_ext F E K h₂ τ
  · rw [tensorNormUnits_normOne, tensorNormUnits_normOne]
  · rw [quadraticBoundaryCocycle_coordinate, quadraticBoundaryCocycle_coordinate, he]

/-- The quadratic connecting class computed by `quadraticNormLift`. -/
def quadraticBoundaryClass : NormOneH1 F E K :=
  lcClass (z) (quadraticBoundaryCocycle_lc F E K h₂ τ t)

theorem quadraticBoundaryClass_spec :
    IsNormBoundary F E K t (quadraticBoundaryClass F E K h₂ τ t) :=
  isNormBoundary_of_splitWeilPoint F E K h₂ τ t _ (z)
    (quadraticBoundaryCocycle_lc F E K h₂ τ t) rfl
    (quadraticBoundaryCocycle_coordinate F E K h₂ τ t)

end Langlands.Endoscopy.LocalDuality
