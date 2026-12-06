import Langlands.JacquetLanglands.Statements
import Langlands.JacquetLanglands.TransferInputs.MatchingTwists
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Exponents.RealPartExistence
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.PadicResidueNormalization

/-!
# Twist compatibility of the Jacquet–Langlands relation
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis

universe u uV uW

section FieldCharacter

open scoped NNReal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A character of `Fˣ` with open kernel has absolute value a real power of the normalized
absolute value (characteristic zero). -/
theorem exists_norm_eq_fieldNormUnits_rpow [CharZero F] (χ : Fˣ →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set Fˣ)) :
    ∃ r : ℝ, ∀ z : Fˣ, ‖(χ z : ℂ)‖ = ((Plancherel.fieldNormUnits F z : ℝ≥0) : ℝ) ^ r := by
  let T := CharZeroLocalField.topologicalData F
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z : Fˣ, ‖(χ z : ℂ)‖ = T.normalizedAbs (z : F) ^ r :=
    ⟨_, fun z => T.norm_eq_normalizedAbs_rpow_of_isOpen_ker χ hχ z⟩
  refine ⟨r, fun z => ?_⟩
  rw [hr z, Plancherel.fieldNormUnits_val]
  congr 1
  exact (T.residueNormalizedAbsoluteValue_eq_normalizedAbs (z : F)).symm

/-- The unitary part `χ · |·|^(-r)` of a character `χ` with `‖χ‖ = |·|^r`. -/
def unitaryPart (χ : Fˣ →* ℂˣ) (r : ℝ) : Fˣ →* ℂˣ :=
  χ * realPowerCharacter (Plancherel.fieldNormUnits F) (-r)

theorem norm_unitaryPart (χ : Fˣ →* ℂˣ) (r : ℝ)
    (hr : ∀ z : Fˣ, ‖(χ z : ℂ)‖ = ((Plancherel.fieldNormUnits F z : ℝ≥0) : ℝ) ^ r) (z : Fˣ) :
    ‖(unitaryPart χ r z : ℂ)‖ = 1 := by
  have hpos : (0 : ℝ) < ((Plancherel.fieldNormUnits F z : ℝ≥0) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Plancherel.fieldNormUnits F z).ne_zero)
  simp only [unitaryPart, MonoidHom.mul_apply, Units.val_mul, norm_mul, coe_realPowerCharacter,
    hr z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]

theorem isOpen_ker_unitaryPart (χ : Fˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fˣ)) (r : ℝ) :
    IsOpen ((unitaryPart χ r).ker : Set Fˣ) := by
  have hν : IsOpen ((Plancherel.fieldNormUnits F).ker : Set Fˣ) := by
    have := Plancherel.fieldNormUnits_isLocallyConstant F
    exact this.isOpen_fiber 1
  refine Subgroup.isOpen_mono (H₁ := χ.ker ⊓ (Plancherel.fieldNormUnits F).ker) ?_
    (hχ.inter hν)
  rintro z ⟨hz, hz'⟩
  have h2 : realPowerCharacter (Plancherel.fieldNormUnits F) (-r) z = 1 :=
    ker_le_realPowerCharacter_ker (Plancherel.fieldNormUnits F) (-r) hz'
  have h1 : χ z = 1 := hz
  change unitaryPart χ r z = 1
  simp only [unitaryPart, MonoidHom.mul_apply, h1, h2, mul_one]

/-- `χ = |·|^r · unitaryPart χ r`. -/
theorem realPowerCharacter_mul_unitaryPart (χ : Fˣ →* ℂˣ) (r : ℝ) :
    realPowerCharacter (Plancherel.fieldNormUnits F) r * unitaryPart χ r = χ := by
  rw [unitaryPart, mul_comm χ, ← mul_assoc, ← realPowerCharacter_add, add_neg_cancel,
    realPowerCharacter_zero]
  ext z
  simp

end FieldCharacter

section EssentiallySquareIntegrable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Twisting by `χ ∘ det` for a character `χ` of `Fˣ` with open kernel preserves essential
square-integrability (characteristic zero). -/
theorem IsEssentiallySquareIntegrable.twist_determinant [CharZero F]
    {ρ : Representation ℂ (GeneralLinear n F) V} (h : IsEssentiallySquareIntegrable ρ)
    (χ : Fˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fˣ)) :
    IsEssentiallySquareIntegrable (Langlands.twist (χ.comp GeneralLinear.determinant) ρ) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨r, hr⟩ := exists_norm_eq_fieldNormUnits_rpow χ hχ
  let ψ : GeneralLinear n F →* ℂˣ := (unitaryPart χ r).comp GeneralLinear.determinant
  have hψ : IsOpen (ψ.ker : Set (GeneralLinear n F)) :=
    (isOpen_ker_unitaryPart χ hχ r).preimage Matrix.GeneralLinearGroup.continuous_det
  have hu : ∀ g, ‖(ψ g : ℂ)‖ = 1 := fun g => norm_unitaryPart χ r hr _
  have e1 : ∀ t, realPowerCharacter (determinantNorm F n) t =
      (realPowerCharacter (Plancherel.fieldNormUnits F) t).comp GeneralLinear.determinant :=
    fun t => rfl
  have hc : realPowerCharacter (determinantNorm F n) (-(s + r)) *
      χ.comp GeneralLinear.determinant =
      ψ * realPowerCharacter (determinantNorm F n) (-s) := by
    rw [e1, e1]
    simp only [ψ, ← MonoidHom.mul_comp]
    congr 1
    rw [unitaryPart, mul_assoc, ← realPowerCharacter_add, mul_comm]
    congr 2
    ring
  refine ⟨s + r, ?_⟩
  have key : Langlands.realPowerTwist (determinantNorm F n) (-(s + r))
      (Langlands.twist (χ.comp GeneralLinear.determinant) ρ) =
      Langlands.twist ψ (Langlands.realPowerTwist (determinantNorm F n) (-s) ρ) := by
    unfold Langlands.realPowerTwist
    rw [twist_twist, twist_twist, hc]
  rw [key]
  exact hs.unitaryTwist ψ hψ hu

end EssentiallySquareIntegrable

section Compatibility

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Twisting a Jacquet–Langlands pair by `χ ∘ det` and `χ ∘ Nrd` gives a Jacquet–Langlands pair
(characteristic zero). -/
theorem IsJacquetLanglandsPair.twist [CharZero F] {ρ : Representation ℂ (GeneralLinear n F) V}
    {ρ' : Representation ℂ Dˣ W} (h : IsJacquetLanglandsPair F D n ρ ρ') (χ : Fˣ →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set Fˣ)) :
    IsJacquetLanglandsPair F D n (Langlands.twist (χ.comp GeneralLinear.determinant) ρ)
      (Langlands.twist (χ.comp (BinaryElementary.Reduced.coefficientNorm F D)) ρ') := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  obtain ⟨hdim, hirr, hess, hirr', hρ, hρ', hc⟩ := h
  have h1 : IsOpen ((χ.comp (GeneralLinear.determinant (n := n))).ker :
      Set (GeneralLinear n F)) :=
    Matrix.GeneralLinearGroup.continuous_det.isOpen_preimage _ hχ
  have h2 : IsOpen ((χ.comp (BinaryElementary.Reduced.coefficientNorm F D)).ker : Set Dˣ) :=
    (continuous_coefficientNorm (F := F) (D := D)).isOpen_preimage _ hχ
  have hτ := (isAdmissible_twist_iff _ ρ h1).2 hρ
  have hτ' := (isAdmissible_twist_iff _ ρ' h2).2 hρ'
  refine ⟨hdim, (isIrreducible_twist_iff _ ρ).2 hirr, hess.twist_determinant χ hχ,
    (isIrreducible_twist_iff _ ρ').2 hirr', hτ, hτ', fun g g' hg => ?_⟩
  obtain ⟨c, hcg, hcg'⟩ := hc g g' hg
  refine ⟨(χ (GeneralLinear.determinant g) : ℂ) * c, ?_, ?_⟩
  · convert hcg.twist _ h1 hτ using 1
    simp only [MonoidHom.comp_apply]
    ring
  · convert hcg'.twist _ h2 hτ' using 1
    simp only [MonoidHom.comp_apply, hg.determinant_eq_coefficientNorm]

/-- The twist compatibility of the Jacquet–Langlands relation in characteristic zero. -/
theorem jacquetLanglandsTwistCompatibility [CharZero F] :
    JacquetLanglandsTwistCompatibility.{u, uV, uW} F D n :=
  fun _ _ χ hχ h => h.twist χ hχ

end Compatibility

end Langlands.JacquetLanglands
