import Langlands.Endoscopy.LocalDuality.QuadraticCocycle
import Langlands.Endoscopy.Rigid.SL2NormOneProof
import Langlands.Endoscopy.Rigid.KottwitzEvaluation

/-! # Evaluating cocharacters of the norm-one torus at the involution -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Rigid
open GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

universe u

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
    [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
    (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "T" => WeilGm.normOneCommGroupScheme A E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "inc" => affinePointsTarget (WeilGm.normOne A E) (WeilGm.normOneι A E) R
local notation "coord" => quadraticCoordinate F E K h₂ τ

/-- One embedding coordinate on the geometric points of the norm-one torus. -/
def normOneCoordinate : affinePoints (WeilGm.normOne A E) R →* Kˣ :=
  (Pi.evalMonoidHom (fun _ : E →ₐ[F] K => Kˣ) τ).comp
    ((splitWeilPoint F E K τ).toMonoidHom.comp inc)

include h₂ in
theorem normOneCoordinate_injective : Function.Injective (normOneCoordinate F E K τ) := by
  intro x y h
  apply normOne_inclusion_injective F E K
  exact splitWeilPoint_ext F E K h₂ τ _ _
    ((tensorNormUnits_normOne F E K x).trans (tensorNormUnits_normOne F E K y).symm) h

private theorem map_neg_one_of_injective [CharZero K] (f : Kˣ →* Kˣ)
    (hf : Function.Injective f) : f (-1) = -1 := by
  have h : (↑(f (-1)) : K) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_sq, one_pow, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp h with h | h
  · have bad : (-1 : Kˣ) = 1 := hf ((Units.ext h).trans (map_one f).symm)
    have he : (-1 : K) = 1 := congrArg Units.val bad
    exact absurd he (by norm_num)
  · exact Units.ext h

theorem normOneCoordinate_generator :
    normOneCoordinate F E K τ (cocharacterEvalHom ((coord).symm 1) (-1)) = -1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hT : IsTorus (T).toGrp := WeilGm.normOne_isTorus_of_finite_separable F E
  have hs := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have h := SL2.NormOneRigidH1.cocharacterEvalHom_bijective hs coord
  exact map_neg_one_of_injective K
    ((normOneCoordinate F E K τ).comp (cocharacterEvalHom ((coord).symm 1)))
    ((normOneCoordinate_injective F E K h₂ τ).comp h.injective)

private theorem coordinate_smul_generator {M : Type*} [AddCommGroup M] (e : M ≃+ ℤ) (x : M) :
    e x • e.symm 1 = x := by
  apply e.injective
  rw [map_zsmul, AddEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]

/-- The parity formula on the actual coefficient point in the Weil restriction. -/
theorem normOneCoordinate_neg_one (x : Y) :
    normOneCoordinate F E K τ (coefficientEvaluation F K T
      (Additive.ofMul (-1 : Kˣ) ⊗ₜ[ULift.{u} ℤ] x)).toMul = (-1 : Kˣ) ^ coord x := by
  let D : Y →+ Additive Kˣ :=
    { toFun := fun y => Additive.ofMul (normOneCoordinate F E K τ (cocharacterEvalHom y (-1)))
      map_zero' := by rw [cocharacterEvalHom_zero, map_one]; rfl
      map_add' := fun y z => by rw [cocharacterEvalHom_add, map_mul]; rfl }
  have h := coordinate_smul_generator coord x
  change (D x).toMul = _
  conv_lhs => rw [← h, map_zsmul, toMul_zsmul]
  exact congrArg (fun a : Kˣ => a ^ coord x) (normOneCoordinate_generator F E K h₂ τ)

end Langlands.Endoscopy.LocalDuality
