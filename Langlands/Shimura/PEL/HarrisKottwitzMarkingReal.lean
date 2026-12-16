import Langlands.Shimura.PEL.HarrisKottwitzMarkingCoefficient
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMModel
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField
import Langlands.AbelianScheme.PolarizedFiniteLevel.RealActionPolarization
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof
import Langlands.Global.RealTensorSplitting

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData KottwitzLocal
open Langlands.CentralSimple Langlands.BaseChange.Unitary Langlands.GroupScheme.SU3Root
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 300000

namespace VirtualReference

/-- The positive square root of a totally positive unit in the real tensor
product, obtained by taking the positive root at every real embedding. -/
def positiveTensorRoot {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (z : Fˣ) (hz : ∀ τ : F →+* ℝ, 0 < τ z.val) : (ℝ ⊗[ℚ] F)ˣ :=
  Units.map (TotallyReal.tensorEquiv F).symm.toMonoidHom
    (MulEquiv.piUnits.symm fun τ => Units.mk0 (√(τ z.val)) (Real.sqrt_pos.mpr (hz τ)).ne')

theorem positiveTensorRoot_mul_self {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (z : Fˣ) (hz : ∀ τ : F →+* ℝ, 0 < τ z.val) :
    (positiveTensorRoot z hz).val * (positiveTensorRoot z hz).val = (1 : ℝ) ⊗ₜ[ℚ] z.val := by
  let e := TotallyReal.tensorEquiv F
  apply e.injective
  have h : e (positiveTensorRoot z hz).val = fun τ => √(τ z.val) := e.apply_symm_apply _
  rw [map_mul, h]
  funext τ
  change √(τ z.val) * √(τ z.val) = _
  rw [Real.mul_self_sqrt (hz τ).le, TotallyReal.tensorEquiv_tmul, one_mul]

/-- A totally positive unit in a self-adjoint field commuting with `g` has a
self-adjoint square root over the reals which still commutes with `g`. -/
theorem exists_real_fixed_sqrt {B F : Type} [Ring B] [Algebra ℚ B]
    [Field F] [NumberField F] [IsTotallyReal F] (σ : AlgebraInvolution ℚ B)
    (g : B) (j : F →+* B) (hc : ∀ x, Commute (j x) g) (hs : ∀ x, σ (j x) = j x)
    (z : Fˣ) (hz : ∀ τ : F →+* ℝ, 0 < τ z.val) :
    ∃ u : (ℝ ⊗[ℚ] B)ˣ, Commute u.val (1 ⊗ₜ[ℚ] g) ∧ σ.baseChange ℝ u.val = u.val ∧
      u.val * u.val = (1 : ℝ) ⊗ₜ[ℚ] j z.val := by
  let i := Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) j.toRatAlgHom
  have hi (w : ℝ ⊗[ℚ] F) : Commute (i w) (1 ⊗ₜ[ℚ] g) ∧ σ.baseChange ℝ (i w) = i w := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, AlgebraInvolution.apply_add, hx.2, hy.2]
      exact ⟨hx.1.add_left hy.1, rfl⟩
    | tmul r a =>
      change Commute (r ⊗ₜ[ℚ] j a) _ ∧ σ.baseChange ℝ (r ⊗ₜ[ℚ] j a) = r ⊗ₜ[ℚ] j a
      rw [AlgebraInvolution.baseChange_tmul, hs]
      refine ⟨?_, rfl⟩
      show _ * _ = _ * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, (hc a).eq]
  let b := positiveTensorRoot z hz
  refine ⟨Units.map i.toMonoidHom b, (hi b.val).1, (hi b.val).2, ?_⟩
  change i b.val * i b.val = _
  rw [← map_mul, positiveTensorRoot_mul_self]
  rfl


variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    {Z : VirtualReference C P v r hAway γ} {Y : VirtualDatum C P v r}

local notation "S" => D.similitudeSubfield γ
local notation "κ" => LocalResidueClosure v.1
variable (M : Marking Z Y) (hD : D.IsDivision)
include hD
local notation "F" => D.similitudeSubfieldFixed γ hD

omit [IsScalarTower ℚ K A] in
/-- The fixed-field unit of a marking is positive at every real embedding. -/
theorem Marking.fixedUnit_positive :
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    ∀ [NumberField (F)] [IsTotallyReal (F)] (τ : F →+* ℝ),
      0 < τ (VirtualChange.fixedUnit hD M.change).val := by
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  intro _ _ τ
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  obtain ⟨ℓ, _, hℓ⟩ := Langlands.AbelianVariety.FrobeniusWeil.exists_prime_ne_zero κ
  let z := VirtualChange.fixedUnit hD M.change
  have hg : 0 < Module.finrank ℚ E * n ^ 2 :=
    Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  have hs (x : F) : D.rationalInvolution (x.val : A) = (x.val : A) :=
    congrArg Subtype.val ((mem_unitaryEmbeddingFixedField
      (D.similitudeSubfieldInvolution γ hD) _).mp x.property)
  exact Z.X.dualWitness.positive_of_polarization_factor P Y.dualWitness
    (Z.ρ.comp (algebraMap F S)) Z.X.polarization ℓ hℓ Z.X.dimension hg Z.X.isPolarization
    (fun x => Z.adjoint x.val x.val (hs x)) Y.polarization Y.isPolarization
    M.iso.hom z.val z.ne_zero M.ratio.symm τ

/-- The marking coefficient is trivial in the real quotient by norms and scalars. -/
theorem Marking.equivalent_real
    (hell : IsElliptic D γ) : M.change.Equivalent ℝ 1 := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (S) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  have hconj (x : F) : IsCMField.complexConj (S) x.val = x.val := by
    let i : (S) →+* ℂ := Classical.choice inferInstance
    apply i.injective
    rw [IsCMField.complexEmbedding_complexConj, ← virtualReferenceConjugation D C hD γ hell,
      (mem_unitaryEmbeddingFixedField (D.similitudeSubfieldInvolution γ hD) x.val).mp x.property]
  let : IsTotallyReal (F) := by
    apply (isTotallyReal_iff_le_maximalRealSubfield (E := (F).toSubfield)).mpr
    intro x hx
    exact (IsCMField.complexConj_eq_self_iff (S) x).mp (hconj ⟨x, hx⟩)
  let : IsScalarTower E K (S) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FiniteDimensional E (S) := Module.Finite.trans K _
  let : NumberField (F) := NumberField.of_module_finite E _
  let z := VirtualChange.fixedUnit hD M.change
  have hs (x : F) : D.rationalInvolution (x.val : A) = (x.val : A) :=
    congrArg Subtype.val ((mem_unitaryEmbeddingFixedField
      (D.similitudeSubfieldInvolution γ hD) _).mp x.property)
  let j := (S).val.toRingHom.comp (algebraMap F S)
  let g := (D.rationalInvolution.underlyingUnit γ).val
  have hc (x : F) : Commute (j x) g :=
    (Algebra.commute_of_mem_adjoin_self x.val.property).symm
  have hz' (τ : F →+* ℝ) : 0 < τ (z⁻¹).val := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (M.fixedUnit_positive hD τ)
  obtain ⟨u, hu, hsu, hsq⟩ := exists_real_fixed_sqrt D.rationalInvolution g j hc hs z⁻¹ hz'
  refine ⟨1, u, hu, ?_⟩
  change (1 : ℝ) ⊗ₜ[ℚ] (1 : A) = (1 : ℝ) •
    ((1 ⊗ₜ[ℚ] j z.val) * D.rationalInvolution.baseChange ℝ u.val * u.val)
  rw [one_smul, hsu, mul_assoc, hsq, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← map_mul, Units.mul_inv, map_one]

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
