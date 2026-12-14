import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPFrame

/-! # Frobenius and the polarization operator on the dual isocrystal -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

section Dual
variable [CharP k p] [PerfectRing k p] {M N : DieudonneModule p k}
local notation "W" => WittVector p k
local notation "QW" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k
variable (e : Module.Dual (WittVector p k) M.X ≃ₗ[(WittVector p k)] N.X)

/-- Evaluation on rational spaces via an integral duality. -/
def dualEvaluation : N.RationalSpace ≃ₗ[QW] Module.Dual QW M.RationalSpace :=
  (extendDualLift QW e).symm

theorem dualEvaluation_tmul (a b : QW) (x : N.X) (y : M.X) :
    dualEvaluation e (a ⊗ₜ[W] x) (b ⊗ₜ[W] y) =
      a * (algebraMap W QW (e.symm x y) * b) := by
  have h : dualEvaluation e (1 ⊗ₜ[W] x) = Module.Dual.baseChange QW (e.symm x) := by
    apply (extendDualLift QW e).injective
    rw [dualEvaluation, LinearEquiv.apply_symm_apply, extendDualLift_baseChange,
      LinearEquiv.apply_symm_apply]
  rw [← show a • ((1 : QW) ⊗ₜ[W] x) = a ⊗ₜ[W] x by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
    map_smul, h, LinearMap.smul_apply, Module.Dual.baseChange_apply_tmul, smul_eq_mul, Algebra.smul_def]

variable (he : ∀ l : Module.Dual (WittVector p k) M.X, e (M.dual.F l) = N.F (e l))
include he in
theorem dualEvaluation_frobenius (x : N.RationalSpace) (y : M.RationalSpace) :
    dualEvaluation e (N.rationalFrobenius x) (M.rationalFrobenius y) =
      (p : QW) * σ (dualEvaluation e x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz, mul_add]
    | tmul b y =>
      have hx : e.symm (N.F x) = M.dual.F (e.symm x) := by
        apply e.injective
        rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have hxy : e.symm (N.F x) (M.F y) =
          WittVector.frobeniusEquiv p k ((p : W) * e.symm x y) := by
        rw [hx]
        change WittVector.frobeniusEquiv p k (e.symm x (M.V (M.F y))) = _
        rw [M.VF, map_smul, smul_eq_mul]
      rw [DieudonneModule.rationalFrobenius_tmul, DieudonneModule.rationalFrobenius_tmul,
        dualEvaluation_tmul, dualEvaluation_tmul, hxy]
      have hm (w : W) : algebraMap W QW (WittVector.frobeniusEquiv p k w) =
          σ (algebraMap W QW w) := (IsFractionRing.ringEquivOfRingEquiv_algebraMap ..).symm
      rw [hm, map_mul, map_natCast, map_mul, map_natCast, map_mul, map_mul]
      ring

include he in
theorem extendDualLift_frobenius (f g : Module.Dual QW M.RationalSpace)
    (h : ∀ z, g (M.rationalFrobenius z) = σ (f z)) :
    N.rationalFrobenius (extendDualLift QW e f) = (p : QW) • extendDualLift QW e g := by
  apply (dualEvaluation e).injective
  rw [map_smul]
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, M.rationalFrobenius z = y :=
    ⟨M.rationalVerschiebung ((p : QW)⁻¹ • y), by
      rw [DieudonneModule.rationalFV, smul_inv_smul₀ (WittVector.FractionRing.p_nonzero p k)]⟩
  rw [dualEvaluation_frobenius e he, LinearMap.smul_apply, dualEvaluation,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h, smul_eq_mul]

end Dual
variable {P : Prerequisites.{0}}
namespace VirtualDatum

section
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
  {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "W" => WittVector p k
local notation "QW" => FractionRing W
local notation "M" => Δ.realization.obj G
local notation "S" => (M).RationalSpace
local notation "σ" => WittVector.FractionRing.frobenius p k

/-- The factor of the prime comes from the dual Frobenius, which is
adjoint to Verschiebung. -/
theorem frameOperator_frobenius (i : Gd ≅ (G).dual Δ.exactness) (μ : Hom0 B (Y.dual P)) :
    letI := Δ.charP
    letI := Δ.perfect
    ∀ f g : Module.Dual QW S, (∀ z, g ((M).rationalFrobenius z) = σ (f z)) →
      (M).rationalFrobenius (frameOperator i μ f) = (p : QW) • frameOperator i μ g := by
  let := Δ.charP
  let := Δ.perfect
  intro f g h
  let N := Δ.realization.obj Gd
  have he (l : Module.Dual W (M).X) : weilDualLift i ((M).dual.F l) = N.F (weilDualLift i l) := by
    have hl : (Δ.dual G).symm ((M).dual.F l) =
        (Δ.realization.obj ((G).dual Δ.exactness)).F ((Δ.dual G).symm l) := by
      apply (Δ.dual G).injective
      rw [LinearEquiv.apply_symm_apply]
      exact ((Δ.intertwines G).1 ((Δ.dual G).symm l)).trans (by
        rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]) |>.symm
    change (Δ.realization.mapHom _ _ i.hom).val ((Δ.dual G).symm _) = _
    rw [hl]
    exact (Δ.realization.mapHom _ _ i.hom).property.1 _
  change (M).rationalFrobenius (Δ.pull p k B (Y.dual P) μ (extendDualLift QW (weilDualLift i) f)) =
    (p : QW) • Δ.pull p k B (Y.dual P) μ (extendDualLift QW (weilDualLift i) g)
  rw [← map_smul, ← extendDualLift_frobenius («M» := (M)) (N := N) (weilDualLift i) he f g h]
  exact (Δ.realization.rationalMap_intertwines (virtualTowerMap p k (X := B) (Y := Y.dual P) μ) _)

end
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
