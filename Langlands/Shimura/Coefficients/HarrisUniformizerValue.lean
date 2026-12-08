import Langlands.Cohomology.DivisibleSystem.HarrisLatticeHom
import Langlands.LinearAlgebra.ModuleScalarCokernel
import Langlands.Shimura.Coefficients.HarrisReduction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The finite free module at a Harris uniformizer-power stage -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Cohomology.DivisibleSystem
open Langlands.Global AdelicFunctoriality Langlands.LinearAlgebra.ModuleScalarCokernel

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable {σ : AlgebraInvolution ℚ A} (ρ : (σ.baseChange K).AlgebraicRepresentation W)
variable (p : FinitePlace ℚ) (U : CompactOpenLevel σ.FiniteAdelicPoints)
variable (l : FinitePlacesAbove K p)

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "O" => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom (fun j : FinitePlacesAbove K p => CoefficientIntegers j.1) l

private def harrisTorsionScalarCokernelIso (m n : ℕ) :
    cokernel ((m : Rcoeff) ^ n • 𝟙 (harrisLatticeAction ρ p U).V) ≅
      (harrisTorsionAction ρ p U m n).V := by
  let Λ := (harrisLatticeAction ρ p U).V
  let t : Λ ⟶ Λ := (m : Rcoeff) ^ n • 𝟙 Λ
  have hr : LinearMap.range t.hom =
      (harrisCoefficientScalarIdeal K p m ^ n • ⊤ : Submodule Rcoeff Λ) := by
    ext x
    exact (mem_principalPower_smul_top (m : Rcoeff) n x).symm
  exact ModuleCat.cokernelIsoRangeQuotient t ≪≫ (Submodule.quotEquivOfEq _ _ hr).toModuleIso

/-- In the λ-factor of the `n`th rational-prime-power stage of the Harris
lattice, reduction by `π ^ n` has the free quotient value indexed by a
basis of the original coefficient representation. -/
def harrisUniformizerStageValueIso (m n : ℕ) {π : O} {e : ℕ}
    (hπ : Irreducible π) (he : 0 < e) (hassoc : Associated (m : O) (π ^ e)) :
    cokernel (π ^ n • 𝟙 ((ModuleCat.extendScalars ev).obj (harrisTorsionAction ρ p U m n).V)) ≅
      ModuleCat.of O (Fin (Module.finrank K W) → O ⧸ (IsLocalRing.maximalIdeal O) ^ n) := by
  let E := ModuleCat.extendScalars.{0, 0, 0} ev
  let Λ := (harrisLatticeAction ρ p U).V
  letI : Algebra Rcoeff O := (ev).toAlgebra
  have hb : Module.Basis (Fin (Module.finrank K W)) O (E.obj Λ) :=
    (harrisLatticeBasis ρ p U).baseChange O
  have hexp : n ≤ e * n := by
    have h : 1 ≤ e := he
    simpa only [one_mul] using Nat.mul_le_mul_right n h
  have hdiv : π ^ n ∣ (m : O) ^ n :=
    (pow_dvd_pow π hexp).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hassoc.symm.dvd n)
  let c : E.obj (harrisTorsionAction ρ p U m n).V ≅ cokernel ((m : O) ^ n • 𝟙 (E.obj Λ)) :=
    E.mapIso (harrisTorsionScalarCokernelIso ρ p U m n).symm ≪≫
      extendScalarsIso ev ((m : Rcoeff) ^ n) Λ ≪≫
      cokernelIsoOfEq (by rw [map_pow, map_natCast])
  refine cokernel.mapIso _ (π ^ n • 𝟙 _) c c (by
    simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]) ≪≫
      nestedCokernelIso (π ^ n) ((m : O) ^ n) hdiv (E.obj Λ) ≪≫
      basisCokernelIso hb (π ^ n) ≪≫ ?_
  rw [← Ideal.span_singleton_pow, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]

end Langlands.Shimura.Coefficients
