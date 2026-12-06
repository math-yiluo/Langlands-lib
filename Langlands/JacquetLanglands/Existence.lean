import Langlands.JacquetLanglands.CentralCharacterCompatibility

/-!
# Existence in the Jacquet–Langlands relation by unitary normalization
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory Langlands.CentralSimple Langlands.Classification
open scoped NNReal

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}

theorem isOpen_ker_fieldNormUnits : IsOpen ((Plancherel.fieldNormUnits F).ker : Set Fˣ) :=
  (Plancherel.fieldNormUnits_isLocallyConstant F).isOpen_fiber 1

/-- Existence of a partner for every irreducible essentially square-integrable representation
of `GL_n(F)`, from the square-integrable case (characteristic zero). -/
theorem exists_isJacquetLanglandsSmoothPair_of_squareIntegrable [CharZero F]
    (hE : ∀ A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F), A.representation.IsIrreducible →
      IsSquareIntegrable A.representation →
        ∃ B : SmoothRep.{0, u, uW} ℂ Dˣ, IsJacquetLanglandsSmoothPair F D n A B)
    (A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F)) (hirr : A.representation.IsIrreducible)
    (hess : IsEssentiallySquareIntegrable A.representation) :
    ∃ B : SmoothRep.{0, u, uW} ℂ Dˣ, IsJacquetLanglandsSmoothPair F D n A B := by
  obtain ⟨s, hs⟩ := hess
  let χ : Fˣ →* ℂˣ := realPowerCharacter (Plancherel.fieldNormUnits F) s
  have hχ : IsOpen (χ.ker : Set Fˣ) :=
    isOpen_ker_realPowerCharacter _ isOpen_ker_fieldNormUnits s
  let A₀ : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F) :=
    SmoothRep.of (Langlands.realPowerTwist (determinantNorm F n) (-s) A.representation)
      hs.isAdmissible.1
  have hirr₀ : A₀.representation.IsIrreducible := (isIrreducible_twist_iff _ _).2 hirr
  obtain ⟨B₀, hB₀⟩ := hE A₀ hirr₀ hs
  have hpair := IsJacquetLanglandsPair.twist hB₀ χ hχ
  have hA : Langlands.twist (χ.comp GeneralLinear.determinant) A₀.representation =
      A.representation :=
    realPowerTwist_cancel_neg (determinantNorm F n) s A.representation
  rw [hA] at hpair
  exact ⟨SmoothRep.of _ hpair.isAdmissible_right.1, hpair⟩

omit [Algebra.IsCentral F D] in
/-- The central character of an irreducible smooth representation has open kernel. -/
theorem isOpen_ker_of_hasScalarCharacter {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ Dˣ W) (hρ : IsSmooth ρ) (hirr : ρ.IsIrreducible) (ω : Fˣ →* ℂˣ)
    (hω : HasScalarCharacter ρ (Units.map (algebraMap F D : F →* D)) ω) :
    IsOpen (ω.ker : Set Fˣ) := by
  have := isTopologicalRing F D
  have : Nontrivial W := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) ρ.asModule
  have hι : Continuous (Units.map (algebraMap F D : F →* D)) :=
    Units.continuous_map (IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D))
  exact hω.isOpen_ker hι hρ

/-- Existence of a partner for every irreducible admissible representation of `Dˣ`, from the
case of unitary central character (characteristic zero). -/
theorem exists_isJacquetLanglandsSmoothPair_of_unitary [CharZero F]
    (hdim : Module.finrank F D = n ^ 2)
    (hE : ∀ B : SmoothRep.{0, u, uW} ℂ Dˣ, B.representation.IsIrreducible →
      IsAdmissible B.representation →
      (∃ ω : Fˣ →* ℂˣ, HasScalarCharacter B.representation
        (Units.map (algebraMap F D : F →* D)) ω ∧ ∀ z : Fˣ, ‖(ω z : ℂ)‖ = 1) →
        ∃ A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F), IsJacquetLanglandsSmoothPair F D n A B)
    (B : SmoothRep.{0, u, uW} ℂ Dˣ) (hirr : B.representation.IsIrreducible)
    (hB : IsAdmissible B.representation) :
    ∃ A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F), IsJacquetLanglandsSmoothPair F D n A B := by
  have := isTopologicalRing F D
  have := units_isTopologicalGroup F D
  have hdeg := reducedDegree_eq_of_finrank hdim
  have hn : (n : ℝ) ≠ 0 := by
    have hpos : 0 < reducedDegree F D := reducedDegree_pos F D
    rw [hdeg] at hpos
    exact_mod_cast hpos.ne'
  obtain ⟨ω, hω⟩ := exists_hasScalarCharacter_divisionUnits (F := F) B.representation hB hirr
  have hωo := isOpen_ker_of_hasScalarCharacter (F := F) B.representation hB.1 hirr ω hω
  obtain ⟨r, hr⟩ := exists_norm_eq_fieldNormUnits_rpow ω hωo
  let t : ℝ := r / n
  let ψ : Fˣ →* ℂˣ := realPowerCharacter (Plancherel.fieldNormUnits F) (-t)
  have hψ : IsOpen (ψ.ker : Set Fˣ) :=
    isOpen_ker_realPowerCharacter _ isOpen_ker_fieldNormUnits (-t)
  have hψN : IsOpen ((ψ.comp (BinaryElementary.Reduced.coefficientNorm F D)).ker : Set Dˣ) :=
    (continuous_coefficientNorm (F := F) (D := D)).isOpen_preimage _ hψ
  have hB₀ := (isAdmissible_twist_iff _ B.representation hψN).2 hB
  let B₀ : SmoothRep.{0, u, uW} ℂ Dˣ := SmoothRep.of _ hB₀.1
  have hirr₀ : B₀.representation.IsIrreducible := (isIrreducible_twist_iff _ _).2 hirr
  have hψpow : ∀ z : Fˣ, (ψ (z ^ n) : ℂ) =
      (realPowerCharacter (Plancherel.fieldNormUnits F) (-r) z : ℂ) := by
    intro z
    have hpos : (0 : ℝ) ≤ ((Plancherel.fieldNormUnits F z : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [ψ, coe_realPowerCharacter, map_pow, Units.val_pow_eq_pow_val]
    rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast hpos]
    congr 2
    simp only [t]
    field_simp
  have hcent : HasScalarCharacter B₀.representation (Units.map (algebraMap F D : F →* D))
      (unitaryPart ω r) := by
    intro z v
    change (ψ (BinaryElementary.Reduced.coefficientNorm F D
        (Units.map (algebraMap F D : F →* D) z)) : ℂ) •
      B.representation (Units.map (algebraMap F D : F →* D) z) v = _
    rw [coefficientNorm_scalar, hdeg, hψpow, hω z v, smul_smul]
    simp only [unitaryPart, MonoidHom.mul_apply, Units.val_mul, mul_comm]
  obtain ⟨A₀, hA₀⟩ := hE B₀ hirr₀ hB₀ ⟨unitaryPart ω r, hcent, norm_unitaryPart ω r hr⟩
  let χ : Fˣ →* ℂˣ := realPowerCharacter (Plancherel.fieldNormUnits F) t
  have hχ : IsOpen (χ.ker : Set Fˣ) :=
    isOpen_ker_realPowerCharacter _ isOpen_ker_fieldNormUnits t
  have hpair := IsJacquetLanglandsPair.twist hA₀ χ hχ
  have hBB : Langlands.twist (χ.comp (BinaryElementary.Reduced.coefficientNorm F D))
      B₀.representation = B.representation := by
    change Langlands.twist (χ.comp (BinaryElementary.Reduced.coefficientNorm F D))
      (Langlands.twist (ψ.comp (BinaryElementary.Reduced.coefficientNorm F D))
        B.representation) = B.representation
    rw [twist_twist, ← MonoidHom.mul_comp]
    have h1 : χ * ψ = 1 := by
      simp only [χ, ψ, ← realPowerCharacter_add, add_neg_cancel, realPowerCharacter_zero]
    rw [h1, MonoidHom.one_comp, twist_one]
  rw [hBB] at hpair
  exact ⟨SmoothRep.of _ hpair.isAdmissible.1, hpair⟩

end Langlands.JacquetLanglands
