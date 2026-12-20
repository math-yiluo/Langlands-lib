import Langlands.Endoscopy.SU21.Unramified
import Langlands.Endoscopy.SU21.TestEvaluation
import Langlands.Endoscopy.SU21.TestEvaluationProof
import Langlands.Endoscopy.SU21.CoefficientProof
import Langlands.Endoscopy.SU21.NormSignProof
import Langlands.Endoscopy.SU21.TestSectionProof
import Langlands.LocalFactor.BrauerKernel.UnramifiedExponent
import Langlands.ClassFieldTheory.Local.ResiduePolynomialUnramifiedLiftProof

/-! # The conductor-zero check at one quarter: proof -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalClassField
  Langlands.LocalFactor.PadicAbelian

namespace Langlands.Endoscopy.SU21

universe u v w

namespace UnramifiedQuarter

section Basic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}

/-- With equal absolute ramification indices, a quadratic extension has residue
cardinality `q ^ 2`. -/
theorem residueCardinality_eq_sq [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    (he : TF.ramificationIndex = TE.ramificationIndex) :
    TE.residueCardinality = TF.residueCardinality ^ 2 := by
  let := TF.relativeResidueAlgebra TE
  have := TF.finite_residueField
  have := TE.finite_residueField
  have h := LocalClassField.residueFinrank_eq_of_ramificationIndex_eq TF TE he.symm
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at h
  have : Module.Finite TF.ResidueField TE.ResidueField := Module.finite_of_finrank_eq_succ h
  change Nat.card TE.ResidueField = Nat.card TF.ResidueField ^ 2
  rw [Module.natCard_eq_pow_finrank (K := TF.ResidueField) (V := TE.ResidueField), h]

/-- The spectral variable `q ^ (-s)` turns sums into products. -/
theorem spectralVariable_add (T : F.TopologicalData) (a b : ℂ) :
    spectralVariable T (a + b) = spectralVariable T a * spectralVariable T b := by
  simp only [spectralVariable, ← Complex.exp_add]
  congr 1
  ring

/-- If `q_E = q ^ 2`, then `q_E ^ (-s) = q ^ (-2s)`. -/
theorem spectralVariable_eq_of_sq (TF : F.TopologicalData) (TE : E.TopologicalData)
    (hq : TE.residueCardinality = TF.residueCardinality ^ 2) (s : ℂ) :
    spectralVariable TE s = spectralVariable TF (2 * s) := by
  simp only [spectralVariable, hq, Nat.cast_pow, Real.log_pow]
  congr 1
  push_cast
  ring

/-- The inverse of a conductor-zero character has conductor zero. -/
theorem multiplicativeConductor_inv_eq_zero (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology) (h : T.multiplicativeConductor χ = 0) :
    T.multiplicativeConductor χ⁻¹ = 0 := by
  rw [T.multiplicativeConductor_eq_zero_iff] at h ⊢
  intro u hu
  show (χ u)⁻¹ = 1
  rw [h u hu, inv_one]

/-- An unramified character `a ↦ z ^ ord a` has conductor zero. -/
theorem multiplicativeConductor_unramifiedCharacter (T : F.TopologicalData) (z : ℂˣ) :
    T.multiplicativeConductor (T.unramifiedCharacterContinuous z) = 0 := by
  rw [T.multiplicativeConductor_eq_zero_iff]
  intro u hu
  change T.unramifiedCharacter z u = 1
  rw [T.unramifiedCharacter_apply]
  have : T.ord (u : F.Carrier) = 0 := by simp [PadicField.TopologicalData.ord, hu]
  rw [this, zpow_zero]

/-- The trivial character has conductor zero. -/
theorem multiplicativeConductor_one (T : F.TopologicalData) :
    T.multiplicativeConductor (1 : @Quasicharacter F.Carrier _ T.topology) = 0 := by
  rw [T.multiplicativeConductor_eq_zero_iff]
  intro u _
  rfl

/-- For conductor-zero characters and a self-dual measure, the abelian epsilon
expression is identically one. -/
theorem epsilon_eq_one (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (hχ : T.multiplicativeConductor χ = 0) (hψ : T.additiveConductor ψ = 0) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx → ∀ s, LocalFactor.PadicAbelian.epsilon T χ ψ dx.measure s = 1 := by
  intro hsd s
  have hm := integerRing_toReal_of_isSelfDual T ψ dx hsd
  rw [hψ] at hm
  simp only [LocalFactor.PadicAbelian.epsilon, epsilonAt, hχ, hψ]
  simp [hm]

/-- The Tate gamma factor of a conductor-zero character for a conductor-zero additive
character and its self-dual measure. -/
theorem tateGamma_eq (T : F.TopologicalData)
    (χ : @Quasicharacter F.Carrier _ T.topology)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (hχ : T.multiplicativeConductor χ = 0) (hψ : T.additiveConductor ψ = 0) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx → ∀ s, TateRecovery.tateGamma T χ ψ dx s =
      (1 - (χ T.uniformizerUnit : ℂ) * spectralVariable T s) /
        (1 - (χ T.uniformizerUnit : ℂ)⁻¹ * spectralVariable T (1 - s)) := by
  intro hsd s
  have hχ' := multiplicativeConductor_inv_eq_zero T χ hχ
  simp only [TateRecovery.tateGamma, LocalFactor.ordinaryGamma, lFactor, lFactorAt, hχ, hχ',
    epsilon_eq_one T χ ψ dx hχ hψ hsd s, ite_true]
  have hinv : ((χ⁻¹ T.uniformizerUnit : ℂˣ) : ℂ) = ((χ T.uniformizerUnit : ℂˣ) : ℂ)⁻¹ := by
    change (((χ T.uniformizerUnit)⁻¹ : ℂˣ) : ℂ) = _
    simp
  rw [hinv, one_mul, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]

/-- The unramified sign takes the value `-1` at the uniformizer. -/
theorem unramifiedSign_uniformizer (T : F.TopologicalData) :
    ((T.unramifiedCharacterContinuous (-1) T.uniformizerUnit : ℂˣ) : ℂ) = -1 := by
  change ((T.unramifiedCharacter (-1) T.uniformizerUnit : ℂˣ) : ℂ) = -1
  rw [T.unramifiedCharacter_uniformizer]
  simp

/-- With equal ramification indices, the unramified sign `a ↦ (-1) ^ ord a` is the
quadratic character of the norm group. -/
theorem isNormSign_unramifiedSign [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    (he : TF.ramificationIndex = TE.ramificationIndex) :
    letI := TF.topology
    letI := TF.valuativeRel
    letI := TF.localField
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
    letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
    IsNormSign E.Carrier (TF.unramifiedCharacterContinuous (-1)) := by
  let := TF.topology
  let := TF.valuativeRel
  let := TF.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  obtain ⟨η₀, ⟨hne, hsq, hker⟩, -⟩ := existsUnique_isNormSign F.Carrier E.Carrier
  have hunits : ∀ u : F.Carrierˣ, TF.discreteValuation (u : F.Carrier) = 1 →
      u ∈ normSubgroup F.Carrier E.Carrier := by
    intro u hu
    have hmem : u ∈ TF.principalUnits 0 := (TF.mem_principalUnits_zero u).2 hu
    rw [← TF.map_normUnits_principalUnits TE he 0] at hmem
    obtain ⟨w, -, rfl⟩ := hmem
    exact ⟨w, rfl⟩
  have hunr : TF.IsUnramifiedCharacter η₀.toMonoidHom := by
    intro u hu
    have h1 : TF.normalizedAbs (u : F.Carrier) = 1 := by
      rw [MonoidHom.mem_ker, ← Units.val_inj, ← NNReal.coe_inj] at hu
      exact hu
    exact (hker u).2 (hunits u ((TF.normalizedAbs_eq_one_iff_discreteValuation _).1 h1))
  have key : ∀ a, η₀ a = (η₀ TF.uniformizerUnit) ^ TF.ord (a : F.Carrier) := fun a =>
    (DFunLike.congr_fun (TF.eq_unramifiedCharacter η₀.toMonoidHom hunr) a).trans
      (TF.unramifiedCharacter_apply _ a)
  have hπ : η₀ TF.uniformizerUnit = -1 := by
    refine eq_neg_one_of_sq_eq_one (hsq _) ?_
    intro h1
    apply hne
    refine ContinuousMonoidHom.ext fun a => ?_
    rw [key a, h1, one_zpow]
    rfl
  have heq : TF.unramifiedCharacterContinuous (-1) = η₀ := by
    refine ContinuousMonoidHom.ext fun a => ?_
    change TF.unramifiedCharacter (-1) a = _
    rw [TF.unramifiedCharacter_apply, key a, hπ]
  rw [heq]
  exact ⟨hne, hsq, hker⟩

/-- The value `x = q ^ (-1/2)` is a real number strictly between zero and one. -/
theorem spectralVariable_half (T : F.TopologicalData) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ spectralVariable T (1 / 2) = r := by
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hlog : 0 < Real.log (T.residueCardinality : ℝ) := Real.log_pos hq
  refine ⟨Real.exp (-(1 / 2) * Real.log T.residueCardinality), Real.exp_pos _, ?_, ?_⟩
  · have h := Real.exp_lt_exp.2
      (show -(1 / 2) * Real.log (T.residueCardinality : ℝ) < 0 by linarith)
    rwa [Real.exp_zero] at h
  · rw [spectralVariable, Complex.ofReal_exp]
    push_cast
    ring_nf

/-- The value of `unramifiedFactor` at `1/4` is `(1 + x + x ^ 2)⁻¹` for `x = q ^ (-1/2)`. -/
theorem unramifiedFactor_quarter (T : F.TopologicalData) :
    unramifiedFactor T (1 / 4) =
      (1 + spectralVariable T (1 / 2) + spectralVariable T (1 / 2) ^ 2)⁻¹ := by
  have h32 : spectralVariable T (2 - 2 * (1 / 4)) = spectralVariable T (1 / 2) ^ 3 := by
    rw [show (2 : ℂ) - 2 * (1 / 4) = 1 / 2 + 1 / 2 + 1 / 2 by norm_num, spectralVariable_add,
      spectralVariable_add]
    ring
  have h1 : 2 * (1 / 4 : ℂ) = 1 / 2 := by norm_num
  have h2 : 1 - 2 * (1 / 4 : ℂ) = 1 / 2 := by norm_num
  obtain ⟨r, hr0, hr1, hx⟩ := spectralVariable_half T
  unfold unramifiedFactor
  rw [h32, h2, h1, hx]
  have hA : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hB : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hr1))
  have hC : ((1 + r + r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hD : ((1 - r ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (sub_ne_zero.2 (ne_of_gt (pow_lt_one₀ hr0.le hr1 (by norm_num))))
  push_cast at hA hB hC hD
  field_simp
  ring

/-- The Tate gamma factor of the trivial character in the conductor-zero case. -/
theorem tateGamma_one (T : F.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology))
    (hψ : T.additiveConductor ψ = 0) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := borel F.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx → ∀ s, TateRecovery.tateGamma T 1 ψ dx s =
      (1 - spectralVariable T s) / (1 - spectralVariable T (1 - s)) := by
  intro hsd s
  rw [tateGamma_eq T 1 ψ dx (multiplicativeConductor_one T) hψ hsd s]
  change (1 - ((1 : ℂˣ) : ℂ) * _) / (1 - ((1 : ℂˣ) : ℂ)⁻¹ * _) = _
  simp

/-- Half-integral spectral variables are powers of `x = q ^ (-1/2)`. -/
theorem spectralVariable_half_pow (T : F.TopologicalData) (a : ℂ) (n : ℕ) (ha : a = n / 2) :
    spectralVariable T a = spectralVariable T (1 / 2) ^ n := by
  rw [ha, spectralVariable, spectralVariable, ← Complex.exp_nat_mul]
  congr 1
  ring

end Basic

section Main

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{v} p}

/-- For trivial inducing characters and the unramified sign, the coefficient factor
equals `unramifiedFactor` at every point. -/
theorem coefficientFactor_eq [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ TF.topology)
    (dx : @AdditiveHaarMeasure F.Carrier _ TF.topology (@borel F.Carrier TF.topology))
    (dz : @AdditiveHaarMeasure E.Carrier _ TE.topology (@borel E.Carrier TE.topology))
    (he : TF.ramificationIndex = TE.ramificationIndex) (hψ : TF.additiveConductor ψ = 0) :
    letI := TF.topology
    letI := TE.topology
    letI := TF.valuativeRel
    letI := TE.valuativeRel
    letI := TF.localField
    letI := TE.localField
    letI : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
    letI := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
    letI := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
    letI := borel F.Carrier
    letI := borel E.Carrier
    letI : BorelSpace F.Carrier := ⟨rfl⟩
    letI : BorelSpace E.Carrier := ⟨rfl⟩
    IsSelfDual ψ dx → IsSelfDual (TF.traceCharacter TE ψ) dz → ∀ s,
      coefficientFactor TF TE ψ dx dz (TF.unramifiedCharacterContinuous (-1)) 1 1 s =
        unramifiedFactor TF s := by
  let := TF.topology
  let := TE.topology
  intro hdx hdz s
  have hq := residueCardinality_eq_sq TF TE he
  have hψE : TE.additiveConductor (TF.traceCharacter TE ψ) = 0 :=
    (TF.additiveConductor_traceCharacter_of_ramificationIndex_eq TE he ψ).trans hψ
  have hη := multiplicativeConductor_unramifiedCharacter TF (-1)
  have hlam : quadraticLambda TF (TF.unramifiedCharacterContinuous (-1)) ψ dx = 1 :=
    epsilon_eq_one TF _ ψ dx hη hψ hdx _
  have hmul : (1 : @Quasicharacter F.Carrier _ TF.topology) * TF.unramifiedCharacterContinuous (-1) =
      TF.unramifiedCharacterContinuous (-1) :=
    ContinuousMonoidHom.ext fun a => by simp
  unfold coefficientFactor
  rw [hlam, hmul, tateGamma_one TE _ dz hψE hdz s, tateGamma_eq TF _ ψ dx hη hψ hdx (2 * s),
    unramifiedSign_uniformizer, spectralVariable_eq_of_sq TF TE hq s,
    spectralVariable_eq_of_sq TF TE hq (1 - s), show (2 : ℂ) * (1 - s) = 2 - 2 * s by ring]
  unfold unramifiedFactor
  simp only [inv_one, one_mul, inv_neg, neg_mul, sub_neg_eq_add]

/-- The conductor-zero check at one quarter, from the coefficient theorem and the
three-gamma evaluation on tensor sections. -/
theorem unramified_of [Algebra F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    (hC : CoefficientStatement F E TF TE) (hT : TestEvaluationStatement F E TF TE) :
    UnramifiedStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ ψ dx dy dz hdx hdy hdz he hψ
  dsimp only
  have hq := residueCardinality_eq_sq TF TE he
  have hψE : TE.additiveConductor (TF.traceCharacter TE ψ) = 0 :=
    (TF.additiveConductor_traceCharacter_of_ramificationIndex_eq TE he ψ).trans hψ
  have hNS := isNormSign_unramifiedSign TF TE he
  have hlam : quadraticLambda TF (TF.unramifiedCharacterContinuous (-1)) ψ dx = 1 :=
    epsilon_eq_one TF _ ψ dx (multiplicativeConductor_unramifiedCharacter TF (-1)) hψ hdx _
  have hcoef := coefficientFactor_eq TF TE ψ dx dz he hψ hdx hdz
  have hres : restrictChar F.Carrier (1 : Quasicharacter E.Carrier) = 1 :=
    ContinuousMonoidHom.ext fun _ => rfl
  have hind : inducingChar (1 : Quasicharacter E.Carrier)
      (1 : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ) = 1 :=
    ContinuousMonoidHom.ext fun _ => by
      change (1 : ℂˣ) * (1 : ℂˣ)⁻¹ = 1
      simp
  have hnorm : normLift F.Carrier (1 : Quasicharacter E.Carrier) = 1 :=
    ContinuousMonoidHom.ext fun _ => rfl
  have hχ1 : ∀ a, ‖(((1 : Quasicharacter E.Carrier) a : ℂˣ) : ℂ)‖ = 1 := fun _ => by simp
  have hμ1 : ∀ a, ‖(((1 : ContinuousMonoidHom (normOne F.Carrier E.Carrier) ℂˣ) a : ℂˣ) : ℂ)‖ = 1 :=
    fun _ => by simp
  refine ⟨hq, hψE, hNS, hlam, ?_, fun s _ _ => hcoef s, unramifiedFactor_quarter TF, ?_⟩
  · have h := (hC ψ dx dy dz hdx hdy hdz 1 1 (TF.unramifiedCharacterContinuous (-1)) hχ1 hμ1 hNS).1
    rw [hres, hind] at h
    have hfun : coefficientFactor TF TE ψ dx dz (TF.unramifiedCharacterContinuous (-1)) 1 1 =
        unramifiedFactor TF := funext hcoef
    rwa [hfun] at h
  · have hts := testSection F.Carrier E.Carrier
    unfold TestSectionStatement at hts
    obtain ⟨⟨φ, h, hsupp, hc⟩, hrest⟩ := hts ψ dz dy hdz hdy
    have hc' : fourierTransform (TF.traceCharacter TE ψ) dz φ (-1) * lineFourier ψ dy h 0 ≠ 0 := hc
    set c := fourierTransform (TF.traceCharacter TE ψ) dz φ (-1) * lineFourier ψ dy h 0 with hcdef
    have hlin : lineFourier ψ dy (c⁻¹ • h : SchwartzBruhat (TraceZero F.Carrier E.Carrier)) 0 =
        c⁻¹ * lineFourier ψ dy h 0 := by
      unfold lineFourier
      rw [← MeasureTheory.integral_const_mul]
      congr 1
      funext t
      change _ * (c⁻¹ * h t) = _
      ring
    obtain ⟨⟨f, hf, -⟩, hw⟩ := hrest 1 1 hχ1 hμ1 (1 / 4) φ (c⁻¹ • h)
    have hwf : whittaker (TF.traceCharacter TE ψ) dz dy f = 1 := by
      have hw' : whittaker (TF.traceCharacter TE ψ) dz dy f =
          fourierTransform (TF.traceCharacter TE ψ) dz φ (-1) *
            lineFourier ψ dy (c⁻¹ • h : SchwartzBruhat (TraceZero F.Carrier E.Carrier)) 0 :=
        hw f hf
      rw [hw', hlin, mul_left_comm]
      exact inv_mul_cancel₀ hc'
    have hre0 : 0 < (1 / 4 : ℂ).re := by norm_num
    have hre1 : (1 / 4 : ℂ).re < 1 / 2 := by norm_num
    obtain ⟨hint, heq⟩ := hT ψ dx dy dz hdx hdy hdz 1 1 hχ1 hμ1 (1 / 4) hre0 hre1 φ (c⁻¹ • h) f
      hsupp hf
    refine ⟨φ, c⁻¹ • h, f, hsupp, hf, hwf, hint, ?_⟩
    beta_reduce at heq
    rw [heq, hres, hind, hnorm, hwf, mul_one, tateGamma_one TF ψ dx hψ hdx,
      tateGamma_one TE _ dz hψE hdz, tateGamma_one TE _ dz hψE hdz]
    simp only [spectralVariable_eq_of_sq TF TE hq]
    rw [spectralVariable_half_pow TF (2 * (1 / 4)) 1 (by norm_num),
      spectralVariable_half_pow TF (1 - 2 * (1 / 4)) 1 (by norm_num),
      spectralVariable_half_pow TF (2 * (1 - 1 / 4)) 3 (by norm_num),
      spectralVariable_half_pow TF (2 * (2 * (1 / 4))) 2 (by norm_num),
      spectralVariable_half_pow TF (2 * (1 - 2 * (1 / 4))) 2 (by norm_num)]
    obtain ⟨r, hr0, hr1, hx⟩ := spectralVariable_half TF
    rw [hx]
    have hB : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hr1))
    have hB2 : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (sub_ne_zero.2 (ne_of_gt (pow_lt_one₀ hr0.le hr1 (by norm_num))))
    have hD : ((1 - r ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (sub_ne_zero.2 (ne_of_gt (pow_lt_one₀ hr0.le hr1 (by norm_num))))
    push_cast at hB hB2 hD
    simp only [pow_one]
    field_simp
    ring

end Main

end UnramifiedQuarter

/-- The conductor-zero check at one quarter for a quadratic extension of `p`-adic fields with
equal absolute ramification indices: the unramified coefficient, its value `(1 + x + x²)⁻¹` at
`s = 1/4`, and a tensor section with Whittaker integral `1` whose intertwined Whittaker integral
is `1 + x + x²`. -/
theorem unramified {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    UnramifiedStatement F E TF TE :=
  UnramifiedQuarter.unramified_of TF TE (coefficientStatement F E TF TE)
    (testEvaluation F E TF TE)

end Langlands.Endoscopy.SU21
