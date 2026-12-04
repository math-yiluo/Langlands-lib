import Langlands.AbelianScheme.ComplexIntegralPeriod
import Langlands.AbelianScheme.Tate.RationalScalars

/-! # Finite-adelic periods of a complex abelian scheme -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

open Global
open TensorProduct.AlgebraTensorModule

local notation "P" => (fun _ : ℕ => True)
local notation "ZR" => ProfiniteIntegerRing
local notation "Af" => FiniteAdeles ℚ

namespace ComplexExponential

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (h : RationalProfiniteIntegerAdeleComparison)

/-- Scalar extension of the diagonal period map to the actual rational Tate module. -/
def adelicPeriodMap :
    letI := Tate.finiteAdeleModule A complexTest P h
    Af ⊗[ℤ] u.periodLattice →ₗ[Af] Tate.RationalFull A complexTest := by
  letI := Tate.finiteAdeleModule A complexTest P h
  exact ((GroupScheme.Tate.toRational A.toGrp complexTest P).comp u.periodTateMap).liftBaseChange Af

private def rationalizeIntegral :
    Af ⊗[ℤ] u.periodLattice ≃ₗ[ℚ] Tate.RationalFull A complexTest :=
  (congr (RationalProfiniteIntegerAdeleComparison.rationalEquiv h).toLinearEquiv.symm
    (LinearEquiv.refl ℤ u.periodLattice)).trans
      ((assoc ℤ ℤ ℚ ℚ ZR u.periodLattice).trans
        ((u.integralPeriodEquiv.restrictScalars ℤ).baseChange
          ℤ ℚ (ZR ⊗[ℤ] u.periodLattice) _))

private theorem adelicPeriodMap_eq_rationalizeIntegral (v : Af ⊗[ℤ] u.periodLattice) :
    u.adelicPeriodMap h v = u.rationalizeIntegral h v := by
  let := Tate.finiteAdeleModule A complexTest P h
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    let e := RationalProfiniteIntegerAdeleComparison.rationalEquiv h
    obtain ⟨z, rfl⟩ := e.surjective a
    change (u.adelicPeriodMap h) (e z ⊗ₜ[ℤ] v) = (u.rationalizeIntegral h) (e z ⊗ₜ[ℤ] v)
    rw [rationalizeIntegral, LinearEquiv.trans_apply, congr_tmul,
      show e.toLinearEquiv.symm (e z) = z from e.symm_apply_apply z]
    induction z using TensorProduct.inductionOn with
    | tmul q a =>
      rw [LinearEquiv.trans_apply, assoc_tmul, LinearEquiv.baseChange_tmul,
        LinearEquiv.refl_apply, LinearEquiv.restrictScalars_apply, integralPeriodEquiv_tmul]
      change Tate.finiteAdeleAction A complexTest P h (e (q ⊗ₜ[ℤ] a))
        ((1 : ℚ) ⊗ₜ[ℤ] u.periodTateMap v) = _
      rw [RationalProfiniteIntegerAdeleComparison.rationalEquiv_tmul, map_mul]
      change Tate.finiteAdeleAction A complexTest P h (algebraMap ℚ Af q)
        (Tate.finiteAdeleAction A complexTest P h
          (RationalProfiniteIntegerAdeleComparison.integralEquiv h a)
          ((1 : ℚ) ⊗ₜ[ℤ] u.periodTateMap v)) = _
      rw [GroupScheme.Tate.finiteAdeleAction_integral_tmul,
        GroupScheme.Tate.finiteAdeleAction_diagonal, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add z w hz hw =>
      simpa only [map_add, TensorProduct.add_tmul] using congrArg₂ (· + ·) hz hw
  | add v w hv hw => simp only [map_add, hv, hw]

/-- Finite-adelic scalar extension of the periods identifies the full rational Tate module. -/
def adelicPeriodEquiv :
    letI := Tate.finiteAdeleModule A complexTest P h
    Af ⊗[ℤ] u.periodLattice ≃ₗ[Af] Tate.RationalFull A complexTest := by
  letI := Tate.finiteAdeleModule A complexTest P h
  exact LinearEquiv.ofBijective (u.adelicPeriodMap h)
    ((funext (u.adelicPeriodMap_eq_rationalizeIntegral h)).symm ▸
      (u.rationalizeIntegral h).bijective)

@[simp]
theorem adelicPeriodEquiv_tmul (a : Af) (v : u.periodLattice) :
    u.adelicPeriodEquiv h (a ⊗ₜ[ℤ] v) =
      Tate.finiteAdeleAction A complexTest P h a
        ((1 : ℚ) ⊗ₜ[ℤ] u.periodTateMap v) := rfl

/-- The same comparison with the finite-adelic extension of rational homology. -/
def adelicRationalPeriodEquiv :
    letI := Tate.finiteAdeleModule A complexTest P h
    Af ⊗[ℚ] (ℚ ⊗[ℤ] u.periodLattice) ≃ₗ[Af] Tate.RationalFull A complexTest := by
  letI := Tate.finiteAdeleModule A complexTest P h
  exact (cancelBaseChange ℤ ℚ Af Af u.periodLattice).trans (u.adelicPeriodEquiv h)

end ComplexExponential

namespace ComplexExponentialSystem

variable (u : ComplexExponentialSystem) (h : RationalProfiniteIntegerAdeleComparison)
  {A B : AbelianScheme ComplexBase}

/-- The finite-adelic period comparison commutes with the Tate map of a homomorphism. -/
theorem adelicPeriodEquiv_naturality (f : A ⟶ B) (v : Af ⊗[ℤ] (u.obj A).periodLattice) :
    Tate.rationalMap complexTest P f ((u.obj A).adelicPeriodEquiv h v) =
      (u.obj B).adelicPeriodEquiv h ((u.periodMap f).baseChange Af v) := by
  let := Tate.finiteAdeleModule A complexTest P h
  let := Tate.finiteAdeleModule B complexTest P h
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [LinearMap.baseChange_tmul, ComplexExponential.adelicPeriodEquiv_tmul]
    change GroupScheme.Tate.rationalMap complexTest P (groupHom f) _ = _
    rw [GroupScheme.Tate.rationalMap_finiteAdeleAction, GroupScheme.Tate.rationalMap_tmul,
      u.periodTateMap_naturality]
  | add v w hv hw => simp only [map_add, hv, hw]

end ComplexExponentialSystem
end Langlands.AbelianScheme
