import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameDeterminant

/-! # The determinant identity for the returned period pairing -/
noncomputable section
open NumberField Langlands.CentralSimple Module
open scoped Matrix TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open VirtualForms HarrisTaylorCMWeilLevel.InitialPolarization
open Langlands.AbelianScheme Langlands.Shimura.RegularHodge

variable {J F M S I : Type} [Field J] [CharZero J] [Field F] [CharZero F] [Algebra J F]
    [Field M] [NumberField M] [IsCMField M] [AddCommGroup S] [Module F S]
    [Fintype I] [DecidableEq I] (b : Basis I ℚ M) (v : Basis I F S)
    (ψ : LinearMap.BilinForm ℚ M) (H : CMTraceBasis M)

/-- Determinant of the averaged rational pairing in the chosen field basis. -/
def periodDet : ℚ := (Matrix.of fun i j => averageForm ψ H (b i) (b j)).det

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (alg : Algebra ℚ M)
local notation "T" => J ⊗[ℚ] M
local notation "V" => J ⊗[ℚ] A
local notation "ι" => algebraMap J F
local notation "ρ" => algebraMap ℚ F
local notation "P" => D.harrisHodgePELForm C
local notation "R" => D.harrisHodgePELFormBaseChange C J

/-- Insert the rational period row and the returned product `z` into the determinant
comparison. The auxiliary CM multiplier `c` does not occur in the result. -/
theorem returnedGram_det (ξ : T →ₗ[J] Module.Dual F S) (op : Module.Dual F S →ₗ[F] S)
    (a c a₀ : M) (hc : c ≠ 0) (z : T) (d : F)
    (i : M →+* A) (hi : ∀ x, i (IsCMField.complexConj M x) = D.involution (i x)) (t : A)
    (hrow : ∀ x, averageForm ψ H 1 (c * (x * a₀)) = P t (t * i x))
    (j : T →ₐ[J] V) (hj : ∀ r x, j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] i x) (u : V)
    (hz : j z = u * D.rationalInvolution.baseChange J u)
    (h : ∀ x y, ξ (x * (1 ⊗ₜ[ℚ] (a * c))) (op (ξ y)) =
      d * (ι) (R ((1 ⊗ₜ[ℚ] t) * j x * u) ((1 ⊗ₜ[ℚ] t) * j y * u))) :
    let L := Matrix.of fun i j => ξ (1 ⊗ₜ[ℚ] b i) (v j)
    (ρ) (Algebra.norm ℚ a) * (L.det ^ 2 * (operatorMatrix v op).det) =
      d ^ Fintype.card I * ((ρ) (periodDet b ψ H) *
        ((ι) (Algebra.norm J z) * (ρ) (Algebra.norm ℚ a₀))) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  refine periodGram_det b v _ (averageForm ψ H) ξ op a c a₀ hc z d ?_
  intro x y
  refine (h x y).trans (congrArg (fun r => d * (ι) r) ?_)
  exact periodGram_returned D C J _ i t (averageForm ψ H) (c * a₀)
    (cm_period_row D C i hi t ψ H c a₀ hrow) j hj u z hz x y

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
