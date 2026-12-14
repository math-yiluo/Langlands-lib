import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayConjugator
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer
import Langlands.Shimura.Coefficients.Algebraic

/-! # The prescribed Hodge form in the rational Frobenius frame -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open Langlands.CentralSimple Langlands.BaseChange.Unitary
open scoped TensorProduct

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A] {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {p : ℕ} {M : Type} [Field M] [Algebra ℚ M] (t : KottwitzTriple D p M)

local notation "σ" => D.rationalInvolution
local notation "a₀" => (σ).underlyingUnit t.rational
local notation "Af" => PrimeToFiniteAdeles p
local notation "aw" => ((σ).baseChange Af).underlyingUnit t.away

open AlgebraInvolution
namespace KottwitzTriple

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
attribute [local instance high] AlgebraicClosure.instAlgebra

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
theorem matching_multiplier (hm : t.HasMatchingAwayComponents) :
    Points.multiplier (σ) Af ((σ).diagonalPoints Af t.rational) = Points.multiplier (σ) Af t.away := by
  apply Units.ext
  apply Subtype.ext
  funext v
  let F := FiniteCompletion ℚ v.val
  let L := AlgebraicClosure F
  let i := IsScalarTower.toAlgHom ℚ F L
  let j := DefiniteForms.primeToEvaluation p v
  have h : IsConj ((σ).pointsMap i ((σ).pointsMap j ((σ).diagonalPoints Af t.rational)))
      ((σ).pointsMap i ((σ).pointsMap j t.away)) := by
    rw [pointsMap_diagonalPoints, pointsMap_diagonalPoints]
    exact hm v
  have he := (Points.multiplier (σ) L).map_isConj h
  rw [isConj_iff_eq, pointsMap_multiplier, pointsMap_multiplier] at he
  exact congrArg Units.val (Units.map_injective i.injective he)

private theorem adjoint_intertwiner {R V : Type} [CommRing R] [Ring V] [Algebra R V]
    (s : AlgebraInvolution R V) (x y : s.similitudes) (v : Vˣ)
    (hm : s.multiplier x = s.multiplier y)
    (hv : (s.underlyingUnit x).val * v.val = v.val * (s.underlyingUnit y).val) :
    s (s.underlyingUnit x).val * v.val = v.val * s (s.underlyingUnit y).val := by
  have h (z : s.similitudes) : (s.underlyingUnit z).val * s (s.underlyingUnit z).val =
      algebraMap R V (s.multiplier z).val :=
    congrArg Units.val ((s.mem_similitudes_iff_units z.val).mp z.property)
  apply (s.underlyingUnit x).isUnit.mul_left_cancel
  rw [← mul_assoc, h, ← mul_assoc, hv, mul_assoc, h, hm, Algebra.commutes]

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (hreg : IsRegularRational D t.rational) (hm : t.HasMatchingAwayComponents)

local notation "w" => t.awayConjugator hreg hm
local notation "g" => (1 : Af) ⊗ₜ[ℚ] (a₀).val
local notation "H" => D.harrisHodgePELFormBaseChange C Af
local notation "V" => (Af ⊗[ℚ] A)

/-- The prescribed form pulled back by the inverse of the away conjugator. -/
def awayHodge : LinearMap.BilinForm Af V :=
  (H).compl₁₂ (((w)⁻¹).mulRightLinearEquiv Af) (((w)⁻¹).mulRightLinearEquiv Af)

local notation "H'" => t.awayHodge C hreg hm

theorem awayHodge_apply (x y : V) : (H') x y = (H) (x * (w).inv) (y * (w).inv) := rfl

theorem awayHodge_perfect : (H').IsPerfPair := by
  let : (H).IsPerfPair := VirtualForms.perfect_baseChange _ (D.harrisHodgePELForm_nondegenerate C)
  unfold awayHodge
  infer_instance

theorem awayHodge_alt : (H').IsAlt := fun x => D.harrisHodgePELFormBaseChange_isAlt C Af (x * (w).inv)

theorem awayHodge_left (a x y : V) : (H') (a * x) y = (H') x
    ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange Af a * y) := by
  rw [awayHodge_apply, awayHodge_apply, mul_assoc, mul_assoc, harrisHodgePELFormBaseChange_left]

theorem awayHodge_right (x y : V) : (H') (x * (g)) y = (H') x (y * (1 ⊗ₜ[ℚ] (σ) (a₀).val)) := by
  have hv : (g) * (w).inv = (w).inv * (aw).val := by
    have he := t.awayConjugator_mul hreg hm
    rw [← one_mul ((g) * _), ← (w).inv_val, mul_assoc, ← mul_assoc (w).val, he, mul_assoc,
      Units.val_inv, mul_one]
  have hs : (1 ⊗ₜ[ℚ] (σ) (a₀).val) * (w).inv =
      (w).inv * (σ).baseChange Af (aw).val := by
    rw [← AlgebraInvolution.baseChange_tmul]
    exact adjoint_intertwiner ((σ).baseChange Af) ((σ).diagonalPoints Af t.rational) t.away
      (w)⁻¹ (t.matching_multiplier hm) hv
  rw [awayHodge_apply, awayHodge_apply, mul_assoc, mul_assoc, hv, hs, ← mul_assoc, ← mul_assoc,
    harrisHodgePELFormBaseChange_right]

/-- Compare the reference form in the rational frame with the prescribed form
in the away frame. -/
theorem exists_awayHodge_change (hD : D.IsDivision) (B : LinearMap.BilinForm Af V)
    [B.IsPerfPair] (hb : B.IsAlt)
    (hl : ∀ a x y, B (a * x) y = B x
      ((D.harrisHodgePELAlgebra C).rationalInvolution.baseChange Af a * y))
    (hr : ∀ a : D.similitudeSubfield t.rational, ∀ x y,
      B (x * (1 ⊗ₜ[ℚ] (a : A))) y = B x (y * (1 ⊗ₜ[ℚ] (σ) (a : A)))) :
    letI := D.similitudeSubfieldField t.rational hD
    ∃ d : (Af ⊗[ℚ] D.similitudeSubfield t.rational)ˣ,
      Algebra.TensorProduct.map (AlgHom.id Af Af) (VirtualChange.conjugation D t.rational hD) d.val = d.val ∧
      ∀ x y, B (x * (w).val) (y * (w).val * VirtualForms.inclusion D t.rational Af d.val) = (H) x y := by
  let := D.similitudeSubfieldField t.rational hD
  let := t.awayHodge_perfect C hreg hm
  obtain ⟨d, hd, he⟩ := VirtualForms.exists_fixed_unit D t.rational hD Af B (H') hreg hb
    (t.awayHodge_alt C hreg hm) (fun a => ⟨_, hl a, t.awayHodge_left C hreg hm a⟩) hr
    (t.awayHodge_right C hreg hm)
  refine ⟨d, hd, fun x y => ?_⟩
  rw [he, awayHodge_apply, mul_assoc, mul_assoc, Units.val_inv, mul_one, mul_one]

end KottwitzTriple
end Langlands.Shimura.PEL.KottwitzPointCount
