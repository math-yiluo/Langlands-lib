import Langlands.Endoscopy.LocalDuality.ExponentialCup
import Langlands.GaloisCohomology.Local.FiniteInvariantProof

/-! # Restriction of the finite evaluation cup in a tower of local fields -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory LocalDuality ClassFieldTheory.Local GaloisCohomology.Local
open Tate groupCohomology Multiplicative
open scoped _root_.CategoryTheory.MonoidalCategory TensorProduct

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem phase_nsmul {r : RationalModIntegers} {v : ℂˣ} (hv : HasPhase r v) (n : ℕ) :
    HasPhase (n • r) (v ^ n) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) r
  change rationalClass a = r at ha
  intro q hq
  have h : rationalClass (q - n • a) = 0 := by rw [map_sub, map_nsmul, ha, hq, sub_self]
  obtain ⟨k, hk⟩ := (ClassFieldTheory.Global.FundamentalClass.rationalClass_eq_zero_iff _).mp h
  have he : periodExp (q : ℂ) = periodExp ((n • a : ℚ) : ℂ) := by
    rw [periodExp, periodExp, Complex.exp_eq_exp_iff_exp_sub_eq_one, ← mul_sub,
      Complex.exp_eq_one_iff]
    have hk' : (k : ℂ) = (q : ℂ) - ((n • a : ℚ) : ℂ) := by exact_mod_cast hk
    exact ⟨k, by rw [← hk', mul_comm]⟩
  rw [he, Units.val_pow_eq_pow_val, ← hv a ha, periodExp, periodExp, nsmul_eq_mul,
    Rat.cast_mul, Rat.cast_natCast, mul_left_comm, Complex.exp_nat_mul]

variable {F E P : Type u} [Field F] [Field E] [Field P] [Algebra F E] [Algebra F P]
    [Algebra E P] [IsScalarTower F E P]

local notation "res" => (AlgEquiv.restrictScalarsHom F : Gal(P/E) →* Gal(P/F))
local notation "A" => unitsRepresentation F P
local notation "B" => unitsRepresentation E P

/-- A lattice identification over a common splitting field, equivariant for
restriction of the Galois action to the upper base field. -/
structure ScalarCup (D : Rep.{u} IntegralScalar.{u} Gal(P/F)) (D' : Rep.{u} IntegralScalar.{u} Gal(P/E)) where
  lattice : D ≃ₗ[IntegralScalar.{u}] D'
  action (σ : Gal(P/E)) (x : D) : lattice (D.ρ (res σ) x) = D'.ρ σ (lattice x)

namespace ScalarCup
variable {D : Rep.{u} IntegralScalar.{u} Gal(P/F)} {D' : Rep.{u} IntegralScalar.{u} Gal(P/E)} (C : ScalarCup D D')

/-- Change the cocharacter factor, leaving the unit factor unchanged. -/
def tensor : (A ⊗[IntegralScalar.{u}] D) →ₗ[IntegralScalar.{u}] (B ⊗[IntegralScalar.{u}] D') :=
  TensorProduct.map (LinearMap.id : A →ₗ[IntegralScalar.{u}] A) C.lattice.toLinearMap

theorem tensor_pure (x : A) (y : D) : C.tensor (x ⊗ₜ[IntegralScalar.{u}] y) = x ⊗ₜ[IntegralScalar.{u}] C.lattice y := rfl

theorem tensor_action (σ : Gal(P/E)) (t : A ⊗[IntegralScalar.{u}] D) :
    C.tensor ((A ⊗ D).ρ (res σ) t) = (B ⊗ D').ρ σ (C.tensor t) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x y =>
    change C.tensor (TensorProduct.map ((A).ρ (res σ)) (D.ρ (res σ)) (x ⊗ₜ[IntegralScalar.{u}] y)) =
      TensorProduct.map ((B).ρ σ) (D'.ρ σ) (C.tensor (x ⊗ₜ[IntegralScalar.{u}] y))
    rw [TensorProduct.map_tmul, tensor_pure, tensor_pure, TensorProduct.map_tmul, C.action]
    rfl

/-- The tensor cocycle of the restricted torus class. -/
def cocycle (z : cocycles₁ (A ⊗ D)) : cocycles₁ (B ⊗ D') := by
  refine ⟨fun σ => C.tensor (z (res σ)), (mem_cocycles₁_iff _).mpr ?_⟩
  intro σ τ
  rw [map_mul]
  refine (congrArg C.tensor ((mem_cocycles₁_iff _).mp z.property (res σ) (res τ))).trans ?_
  rw [map_add, tensor_action]
  rfl

theorem inverse_action (σ : Gal(P/E)) (x : D') :
    C.lattice.symm (D'.ρ σ x) = D.ρ (res σ) (C.lattice.symm x) := by
  apply C.lattice.injective
  rw [LinearEquiv.apply_symm_apply, C.action, LinearEquiv.apply_symm_apply]

/-- Restrict the character and its integral logarithm boundary. -/
def character (κ : fixedDual (integralAction D)) : fixedDual (integralAction D') := by
  refine ⟨κ.val.comp C.lattice.symm.toLinearMap.toAddMonoidHom.toMultiplicative, ?_⟩
  intro σ x
  change κ.val (ofAdd (C.lattice.symm (D'.ρ σ x))) = κ.val (ofAdd (C.lattice.symm x))
  rw [C.inverse_action]
  exact κ.property (res σ) _

def boundary (b : Gal(P/F) → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (σ : Gal(P/E)) : D' →ₗ[IntegralScalar.{u}] IntegralScalar.{u} :=
  (b (res σ)).comp C.lattice.symm.toLinearMap

theorem exponential {κ : fixedDual (integralAction D)} {b : Gal(P/F) → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}}
    (hb : IsExponentialBoundary D κ b) :
    IsExponentialBoundary D' (C.character κ) (C.boundary b) := by
  obtain ⟨hb, f, hf, he⟩ := hb
  refine ⟨?_, f.comp C.lattice.symm.toLinearMap.toAddMonoidHom, fun x => hf _, ?_⟩
  · intro σ τ x
    simp only [boundary, LinearMap.comp_apply, LinearEquiv.coe_coe, map_mul, hb (res σ) (res τ),
      inverse_action, map_inv]
  · intro σ x
    change ((b (res σ) (C.lattice.symm x)).down : ℂ) =
      f (C.lattice.symm (D'.ρ σ⁻¹ x)) - f (C.lattice.symm x)
    rw [C.inverse_action, map_inv, he]

private theorem contract (b : Gal(P/F) → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (σ : Gal(P/E)) (t : A ⊗[IntegralScalar.{u}] D) :
    contractRight B D' (C.boundary b σ) (C.tensor t) = contractRight A D (b (res σ)) t := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x y =>
    rw [tensor_pure]
    change b (res σ) (C.lattice.symm (C.lattice y)) • x = b (res σ) y • x
    rw [LinearEquiv.symm_apply_apply]

theorem cup (b : Gal(P/F) → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (z : cocycles₁ (A ⊗ D)) (σ τ : Gal(P/E)) :
    evaluationCup B D' (C.boundary b) (C.cocycle z).val (σ, τ) =
      evaluationCup A D b z.val (res σ, res τ) := by
  change contractRight B D' (C.boundary b σ) ((B ⊗ D').ρ σ (C.tensor (z (res τ)))) = _
  rw [← tensor_action, contract]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [ValuativeExtension F E]
    [FiniteDimensional F P] [IsGalois F P] [FiniteDimensional E P] [IsGalois E P]
    (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra P K] [IsScalarTower F P K]
    [Algebra F L] [Algebra E L] [Algebra P L] [IsScalarTower F P L]
    [IsScalarTower E P L] [IsScalarTower F E L]
    [IsSepClosure F K] [IsSepClosure F L] [IsSepClosure E L]

open BrauerComparison in
theorem invariant_restrict (hc : Continuous (algebraMap F E)) (a : relativeCohomology F P 2) :
    finiteInvariant E P L (relativeRestriction F E P 2 a) =
      Module.finrank F E • finiteInvariant F P K a := by
  classical
  rw [finiteInvariant_relativeRestriction F P L E hc]
  obtain ⟨X, e, rfl⟩ := exists_relativeClass_eq (K := F) (L := P) a
  rw [finiteInvariant_relativeClass F P L X e, finiteInvariant_relativeClass F P K X e]

/-- Restriction raises the value of the finite pairing to the extension degree. -/
theorem value (hc : Continuous (algebraMap F E))
    {b : Gal(P/F) → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}}
    {z : cocycles₁ (A ⊗ D)} {v : ℂˣ}
    (hv : HasCupValue A D (finiteInvariant F P K) b z v) :
    HasCupValue B D' (finiteInvariant E P L) (C.boundary b) (C.cocycle z)
      (v ^ Module.finrank F E) := by
  obtain ⟨c, he, hp⟩ := hv
  refine ⟨mapCocycles₂ res (restrictionCoefficients F E P) c, ?_, ?_⟩
  · funext ⟨σ, τ⟩
    rw [C.cup]
    exact congrFun he (res σ, res τ)
  · have h := invariant_restrict K L hc (H2π A c)
    rw [relativeRestriction, H2π_comp_map_apply] at h
    rw [h]
    exact phase_nsmul hp _

end ScalarCup
end Langlands.Endoscopy.Weighted
