import Langlands.Shimura.PEL.HarrisAutomorphicCharacterSpectralDecomposition
import Langlands.Shimura.PEL.HarrisAutomorphicHeckeCohomologyCount
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaReduction
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof
import Langlands.Shimura.PEL.HarrisKottwitzAutomorphicScaleTwist
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential
import Langlands.Shimura.PEL.HarrisNormOneRegularCharacterReduction
import Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility
import Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationProof
import Langlands.Shimura.Unitary.SimilitudeLieChart
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart

/-! # The real degree in automorphic isolation -/

noncomputable section

open NumberField
open scoped Classical InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "ν" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "ϕ" => D.complexLieChartEquiv C

private theorem conj_exp_mul_exp (z : ℂ) :
    starRingEnd ℂ (Complex.exp z) * Complex.exp z = (Real.exp (2 * z.re) : ℂ) := by
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  apply Complex.ext
  · simp [Complex.add_re]
    ring
  · simp [Complex.add_im]

set_option maxHeartbeats 850000 in
omit [IsScalarTower ℚ F A] in
/-- The finite vectors of a norm-one unitary real representation with a central character
are essentially unitarizable in the Harris matrix chart. -/
theorem RealRepresentation.isHarrisEssentiallyUnitarizable_compactAction
    (P : RealRepresentation.{0, 0, 0, 0} D C) (hP : P.IsUnitaryOnNormOne)
    {ω : Subgroup.center ((σ).Points ℝ) →* ℂˣ} (hω : HasCentralCharacter σ P.linearAction ω) :
    IsHarrisEssentiallyUnitarizable (P.compactAction.comp (κ).symm.toMonoidHom)
      (P.lie.comp (ϕ).symm.toLieHom) := by
  obtain ⟨c, hc⟩ := D.exists_scaleCharacterExponent ω (P.continuous_of_hasCentralCharacter hω)
  have hscalar (t : ℝ) :
      starRingEnd ℂ (ω (scalarCentral σ (positiveRealScalarExp t).val) : ℂ) *
        (ω (scalarCentral σ (positiveRealScalarExp t).val) : ℂ) =
      (Real.exp (2 * c.re * t) : ℂ) := by
    rw [hc, conj_exp_mul_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 2
    ring
  refine ⟨c.re, InnerProductSpace.toCore, ?_, ?_⟩
  · intro k v w
    let k' := (κ).symm k
    let g : (σ).Points ℝ := k'.val
    let a : ℝ := |(multiplier σ g : ℝ)|
    have ha : 0 < a := abs_pos.2 (multiplier σ g).ne_zero
    have hscale : scale σ g = (positiveRealScalarExp (Real.log a / 2)).val := by
      apply Units.ext
      change Real.sqrt a = Real.exp (Real.log a / 2)
      rw [← Real.log_sqrt ha.le, Real.exp_log (Real.sqrt_pos.2 ha)]
    have hν : (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier k =
        multiplier σ g := by
      rw [← (κ).apply_symm_apply k]
      exact C.realSimilitudesEquiv_multiplier D.totallyRealBasis g
    have ha' : Real.exp (2 * c.re * (Real.log a / 2)) = a ^ c.re := by
      rw [Real.rpow_def_of_pos ha]
      congr 1
      ring
    change ⟪P.action g (v : P.Space), P.action g (w : P.Space)⟫_ℂ =
      ((|(↑((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier k) : ℝ)| ^
        c.re : ℝ) : ℂ) * ⟪(v : P.Space), (w : P.Space)⟫_ℂ
    rw [P.inner_action_action hP ω hω, hscale, hscalar, hν, ha']
  · intro Y hY v w
    rw [← D.complexLieChartEquiv_image_realForm C] at hY
    obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hY
    let Z := (1 : ℂ) ⊗ₜ[ℝ] X
    have hfactor : ((ϕ) Z).factor.re = ν X := by
      rw [D.complexLieChartEquiv_tmul C, one_smul]
      rfl
    have hinner (t : ℝ) :
        ⟪P.action (D.pointsExp C (t • X)) (v : P.Space),
          P.action (D.pointsExp C (t • X)) (w : P.Space)⟫_ℂ =
        (Real.exp (c.re * ν X * t) : ℂ) * ⟪(v : P.Space), (w : P.Space)⟫_ℂ := by
      rw [P.inner_action_action hP ω hω, scale_pointsExp D C, hscalar]
      congr 3
      ring
    have hderiv := (P.differentiates X v).inner ℂ (P.differentiates X w)
    have hreal : HasDerivAt (fun t : ℝ => Real.exp (c.re * ν X * t)) (c.re * ν X) 0 := by
      simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (c.re * ν X)).exp
    have hderiv' := hreal.ofReal_comp.mul_const ⟪(v : P.Space), (w : P.Space)⟫_ℂ
    change ⟪(P.lie ((ϕ).symm ((ϕ) Z)) v : P.Space), (w : P.Space)⟫_ℂ +
      ⟪(v : P.Space), (P.lie ((ϕ).symm ((ϕ) Z)) w : P.Space)⟫_ℂ =
      ((c.re * ((ϕ) Z).factor.re : ℝ) : ℂ) * ⟪(v : P.Space), (w : P.Space)⟫_ℂ
    rw [LieEquiv.symm_apply_apply, hfactor]
    rw [show (fun t => ⟪P.action (D.pointsExp C (t • X)) (v : P.Space),
        P.action (D.pointsExp C (t • X)) (w : P.Space)⟫_ℂ) = _ from funext hinner] at hderiv
    rw [add_comm]
    simpa only [Z, zero_smul, D.pointsExp_zero C, _root_.map_one, one_apply_eq_self] using
      hderiv.unique hderiv'

end Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean Langlands.Shimura.LevelHecke KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "ha" => D.positiveRealScalarStabilizer_ad C
local notation "χ₀(" χ ")" => (scalarCharacter D χ)⁻¹
local notation "Aχ(" χ ")" => D.automorphicCharacterForms C z χ₀(χ)
local notation "Wχ(" χ ")" => D.coefficientCharacterVectors C z (χ₀(χ))⁻¹ ρ
local notation "κξ(" χ ")" => D.coefficientCharacterKAction C z (χ₀(χ))⁻¹ hz ρ
local notation "δξ(" χ ")" => D.coefficientCharacterLieAction C z (χ₀(χ))⁻¹ ha ρ
local notation "κA(" χ ")" => D.automorphicCharacterKAction C z χ₀(χ) hz
local notation "δA(" χ ")" => D.automorphicCharacterLieAction C z χ₀(χ) ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
omit [IsScalarTower ℚ F A] in
private theorem subsingleton_automorphicCharacterCohomology_of_ne
    (hdiv : D.IsDivision) (hr : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hreg : AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (i : ℕ) (hi : i ≠ r) :
    Subsingleton ((D.archimedeanPair C).tensorCohomology (V := Aχ(χ)) (W := Wχ(χ))
      (κA(χ)) (δA(χ)) (κξ(χ)) (δξ(χ)) i) := by
  have : Module.Finite ℂ D.complexLieAlgebra := D.finite_complexLieAlgebra
  obtain ⟨T, P, U, _, _, _, Ψ, hP, hsum⟩ :=
    harrisAutomorphicCharacterSpectralDecomposition D C hdiv χ₀(χ)
  have hχ₀ : (χ₀(χ))⁻¹ = scalarCharacter D χ := MonoidHom.ext fun a => inv_inv _
  have hcoh (t : T) : Subsingleton ((D.archimedeanPair C).tensorCohomology
      (V := (P t).finitePart.toSubmodule) (W := Wχ(χ))
      (P t).compactAction (P t).lie (κξ(χ)) (δξ(χ)) i) := by
    obtain ⟨ω, hω⟩ := (hP t).2.1
    let Q (a : Algebra K ℂ) : Prop :=
      letI := a
      Nontrivial (relativeCohomology D C ρ (P t) i) → i = r + 1 - 1
    have hdeg : Q (algebraMap K ℂ).toAlgebra :=
      cmHarrisActualDegreeConcentration D C hr (algebraMap K ℂ) ρ hρ hreg
      (P t).finitePart.toSubmodule (P t).compactAction (P t).lie (P t).isGKModule
      (harrisRealFinitePartIrreducibility D C hr ω (P t) hω)
      (isAdmissibleGKModule_compactAction D C (P t))
      (RealRepresentation.isHarrisEssentiallyUnitarizable_compactAction D C (P t)
        (hP t).1 hω) i
    have hdeg' : Q ‹Algebra K ℂ› := congrArg Q toAlgebra_algebraMap ▸ hdeg
    have hzero : Subsingleton (relativeCohomology D C ρ (P t) i) :=
      not_nontrivial_iff_subsingleton.mp fun h =>
        hi (by simpa only [Nat.add_sub_cancel] using hdeg' h)
    exact (coefficientCharacterCohomologyEquiv D C ρ hχ _ hχ₀ (P t) i).injective.subsingleton
  have hmaps (t : T) := (hP t).2.2.2.2
  let d := HarishChandraPair.spectralDecomposition (V := Aχ(χ)) (ρ := κA(χ)) (π := δA(χ))
    (N := fun t => ↥(P t).finitePart.toSubmodule)
    (ρN := fun t => (P t).compactAction) (πN := fun t => (P t).lie)
    (U := U) (Ψ := Ψ) (fun t => (hmaps t).1) hsum
    (fun t => (hmaps t).2.1) (fun t => (hmaps t).2.2.1)
  let e := d.tensorCohomologyEquivDirectSum (E := Wχ(χ)) (D.archimedeanPair C) (κξ(χ)) (δξ(χ)) i
  exact ⟨fun v w => e.symm.injective (DFinsupp.ext fun p => (hcoh p.1).elim _ _)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- At any compact open level, the Harris automorphic cohomology of the inverse
coefficient character vanishes outside degree `r` for regular coefficients. -/
theorem subsingleton_automorphicCharacterLevelCohomology_of_ne
    (hdiv : D.IsDivision) (hr : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)
    (hρ : Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))))
    (hreg : AlgebraInvolution.IsRegularHighestWeight (r + 1) ρ)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (hχ : HasCentralCharacter D.rationalInvolution (D.coefficientRepresentation ρ) χ)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) (i : ℕ) (hi : i ≠ r) :
    Subsingleton (D.automorphicCharacterLevelCohomology C z χ₀(χ) hz ha J.subgroup ρ i) := by
  have : Module.Finite ℚ A := D.finite_rat
  have := subsingleton_automorphicCharacterCohomology_of_ne D C ρ hdiv hr hρ hreg hχ i hi
  have hinj := fixedLevelLeg_injective (W := Aχ(χ)) (E := Wχ(χ)) (κA(χ)) (δA(χ))
    (D.automorphicCharacterFiniteAction_commute_k C z χ₀(χ) hz)
    (D.automorphicCharacterFiniteAction_commute_lie C z χ₀(χ) ha)
    (D.archimedeanPair C) (κξ(χ)) (δξ(χ)) i
    (isSmooth_cmHarrisAutomorphicCharacterFiniteAction D C χ₀(χ)) J
  exact hinj.subsingleton

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
