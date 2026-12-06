import Langlands.Shimura.Unitary.HarrisAutomorphicChartRestriction

/-! # Chart restrictions of Harris automorphic forms at arbitrary normalized points -/

noncomputable section

open NumberField _root_.Algebra Langlands.QuotientIntegration
open scoped Classical ContDiff Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower E F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "Gℝ" => HarrisRealGroup n I d
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup n I d
local notation "σℝ" => harrisArchimedeanInvolution n I d
local notation "j" => (σℝ).unitaryInclusion
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "𝔲" => HarrisUnitaryLieModel n I d

private local instance : Fintype I := Fintype.ofFinite I

/-- The unitary lattice at a specified normalized adelic point. -/
abbrev normalizedChartLatticeAt (U : CompactOpenLevel Gf) (x : G₁ × Gf) :=
  D.chartUnitaryLattice C U (chart x.1.val) x.2

variable (χ : positiveRealScalars →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C z χ
local notation "LevelForms(" U ")" => fixedVectors (R := ℂ) (V := Forms)
  (D.automorphicCharacterFiniteAction C z χ) (U).subgroup

omit [Module.Finite ℚ A] in
/-- A fixed-level form is unchanged by right multiplication by a level element. -/
theorem harrisChartForm_finite_mul (U : CompactOpenLevel Gf) (f : LevelForms(U))
    (k : U.subgroup) (x : D.AdelicPoints) :
    f.1.1.1 (x.1, x.2 * k.val) = f.1.1.1 x := by
  have h := congrArg (fun φ : Forms => φ.1.1 x) (f.2 k)
  change (D.finiteTranslation k.1 (D.automorphicToSmooth C f.1.1)).1 x = f.1.1.1 x at h
  simp only [CentralSimpleUnitaryData.finiteTranslation_apply_coe] at h
  exact h

omit [Module.Finite ℚ A] in
/-- A character form is invariant under the left rational diagonal action. -/
theorem harrisChartForm_rational_mul (f : Forms) (γ : (σ).similitudes) (x : D.AdelicPoints) :
    f.1.1 (D.rationalDiagonal γ * x) = f.1.1 x := by
  obtain ⟨_, h, _⟩ := (D.mem_automorphicForms_iff C f.1.1).mp f.1.2
  exact h γ x

private def chartRealPoint (t : Gℝ) : (σ).Points ℝ :=
  (chart).symm t

omit [Module.Finite ℚ A] in
private theorem chartRealPoint_mul (t v : Gℝ) :
    D.chartRealPoint C (t * v) = D.chartRealPoint C t * D.chartRealPoint C v :=
  (chart).symm.map_mul t v

private def chartFunction (t : Gℝ) (g : Gf) (f : Forms) (u : Gᵘ) : ℂ :=
  f.1.1 (D.chartRealPoint C (t * j u), g)

private theorem chartFunction_invariant (U : CompactOpenLevel Gf) (t : Gℝ) (g : Gf)
    (f : LevelForms(U)) (δ : D.chartUnitaryLattice C U t g) (u : Gᵘ) :
    D.chartFunction C χ t g f.val (δ.val * u) = D.chartFunction C χ t g f.val u := by
  obtain ⟨γ, hγ⟩ := δ.property
  have hγf := AlgebraInvolution.mem_arithmeticSubgroup_iff.mp γ.property.1
  let k : U.subgroup := ⟨g⁻¹ * (σ).finiteAdelicDiagonal γ.val * g, hγf⟩
  have h₁ : t * j (δ.val * u) = C.rationalMap γ.val * (t * j u) := by
    rw [← hγ, _root_.map_mul, D.chartUnitaryMap_inclusion]
    group
  have h₂ : g * k.val = (σ).finiteAdelicDiagonal γ.val * g := by
    dsimp only [k]
    group
  have hchart : D.chartRealPoint C (C.rationalMap γ.val) = (σ).diagonalPoints ℝ γ.val := by
    change C.realSimilitudesHomeomorph.symm (C.rationalMap γ.val) = _
    rw [← C.realSimilitudesHomeomorph_diagonal, ContinuousMulEquiv.symm_apply_apply]
  unfold chartFunction
  rw [h₁, D.chartRealPoint_mul, hchart]
  let p : D.AdelicPoints := ((σ).diagonalPoints ℝ γ.val * D.chartRealPoint C (t * j u), g)
  calc
    f.1.1.1 p = f.1.1.1 (p.1, p.2 * k.val) := (D.harrisChartForm_finite_mul C χ U f k p).symm
    _ = f.1.1.1 (D.rationalDiagonal γ.val * (D.chartRealPoint C (t * j u), g)) := by
      change f.1.1.1 (_, g * k.val) = f.1.1.1 (_, (σ).finiteAdelicDiagonal γ.val * g)
      rw [h₂]
      rfl
    _ = _ := D.harrisChartForm_rational_mul C χ f.val γ.val _

omit [Module.Finite ℚ A] in
private theorem contDiffAt_chartFunction (t : Gℝ) (g : Gf) (f : Forms) (u : Gᵘ) :
    ContDiffAt ℝ ∞ (fun Y : 𝔲 =>
      D.chartFunction C χ t g f (harrisUnitaryExp n I d Y * u)) 0 := by
  let point (Y : 𝔲) := D.chartRealPoint C (t * j (harrisUnitaryExp n I d Y * u))
  let coord (Y : 𝔲) := D.realCoordinates (point Y).realElement
  let e := (D.realMatrixEquiv C).symm.toLinearEquiv.trans D.realCoordinates
  have hcoord : ContDiff ℝ ∞ coord := by
    change ContDiff ℝ ∞ (fun Y : 𝔲 =>
      e (t.1.1.val * (NormedSpace.exp (Y : M) * u.1.val)))
    apply e.toLinearMap.toContinuousLinearMap.contDiff.comp
    exact contDiff_const.mul
      (((Langlands.LinearLieGroup.contDiff_exp M).comp
        (HarrisUnitaryLieModel n I d).subtypeL.contDiff).mul contDiff_const)
  obtain ⟨Ω, F₀, hΩ, h₀, hF₀, hf⟩ :=
    D.smoothFunctions_isSmoothIn (D.automorphicToSmooth C f.1) g (point 0)
  change coord 0 ∈ Ω at h₀
  let hOpen := hΩ.mem_nhds h₀
  refine ((hF₀.contDiffAt hOpen).comp 0 hcoord.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hcoord.continuous.continuousAt.preimage_mem_nhds hOpen] with Y hY
  exact hf (point Y) hY

/-- A fixed-level form restricts to the unitary quotient at a specified normalized adelic point. -/
def harrisAutomorphicChartRestrictionAt (U : CompactOpenLevel Gf) (x : G₁ × Gf) :
    LevelForms(U) →ₗ[ℂ] harrisUnitarySmoothQuotient n I d (D.normalizedChartLatticeAt C U x) where
  toFun f := ⟨descend (D.normalizedChartLatticeAt C U x)
      (D.chartFunction C χ (chart x.1.val) x.2 f.val)
      (D.chartFunction_invariant C χ U (chart x.1.val) x.2 f),
    fun u => D.contDiffAt_chartFunction C χ (chart x.1.val) x.2 f.val u⟩
  map_add' f f' := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl

/-- Chart restriction evaluates the original form at the specified frame and finite point. -/
theorem harrisAutomorphicChartRestrictionAt_apply (U : CompactOpenLevel Gf)
    (x : G₁ × Gf) (f : LevelForms(U)) (u : Gᵘ) :
    (D.harrisAutomorphicChartRestrictionAt C χ U x f).val
        (leftQuotientMap (D.normalizedChartLatticeAt C U x) u) =
      f.val.val.val ((chart).symm (chart x.1.val * j u), x.2) := rfl

/-- The restriction to a family of normalized adelic points. -/
def harrisAutomorphicChartFamilyRestriction (U : CompactOpenLevel Gf)
    (b : D.NormalizedChartIndex U → G₁ × Gf) :
    LevelForms(U) →ₗ[ℂ] ∀ i : D.NormalizedChartIndex U,
      harrisUnitarySmoothQuotient n I d (D.normalizedChartLatticeAt C U (b i)) :=
  LinearMap.pi fun i => D.harrisAutomorphicChartRestrictionAt C χ U (b i)
/-- The chart restriction at the chosen double-coset representatives is the family
restriction at those representatives. -/
theorem harrisAutomorphicChartRestriction_eq_familyRestriction (U : CompactOpenLevel Gf) :
    D.harrisAutomorphicChartRestriction C χ U =
      D.harrisAutomorphicChartFamilyRestriction C χ U fun i => i.out := by
  refine LinearMap.ext fun f => funext fun i => Subtype.ext (funext fun q => ?_)
  refine Quotient.inductionOn' q fun u => ?_
  exact (D.harrisAutomorphicChartRestriction_apply C χ U f i u).trans
    (D.harrisAutomorphicChartRestrictionAt_apply C χ U i.out f u).symm

private theorem exists_chartValue (U : CompactOpenLevel Gf)
    (b : D.NormalizedChartIndex U → G₁ × Gf)
    (hb : ∀ i, DoubleCoset.mk D.normalizedRationalDiagonal.range
      (D.normalizedLevelOpen U).toSubgroup (b i) = i) (s : G₁) (g : Gf) :
    ∃ (i : D.NormalizedChartIndex U) (u : Gᵘ) (r : positiveRealScalars), ∀ f : LevelForms(U),
      (χ r : ℂ) * f.val.val.val (s.val, g) =
        (D.harrisAutomorphicChartRestrictionAt C χ U (b i) f).val
          (leftQuotientMap (D.normalizedChartLatticeAt C U (b i)) u) := by
  let Γ := D.normalizedRationalDiagonal.range
  let K := D.normalizedLevelOpen U
  let i : D.NormalizedChartIndex U := DoubleCoset.mk Γ K.toSubgroup (s, g)
  have hi : DoubleCoset.mk Γ K.toSubgroup (b i) = DoubleCoset.mk Γ K.toSubgroup (s, g) := hb i
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, h⟩ := DoubleCoset.eq.mp hi
  let y : (σℝ).multiplier.ker := ⟨chart k.1.val, hk.1⟩
  let u := (σℝ).unitaryEquivKernel.symm y
  have hu : j u = chart k.1.val :=
    congrArg Subtype.val ((σℝ).unitaryEquivKernel.apply_symm_apply y)
  let a := (σ).diagonalPoints ℝ γ
  let r : positiveRealScalars := ⟨scale σ a, scale_mem_positiveRealScalars σ a⟩
  let p : D.AdelicPoints := ((b i).1.val * k.1.val, (b i).2)
  have hreal : s.val = (normalized σ a).val * (b i).1.val * k.1.val :=
    congrArg (fun x : G₁ × Gf => x.1.val) h
  have hpoint : ((s.val * scalarPoint σ r.val, g) : D.AdelicPoints) =
      ((D.rationalDiagonal γ * p).1, (D.rationalDiagonal γ * p).2 * k.2) := by
    apply Prod.ext
    · change s.val * scalarPoint σ r.val = a * ((b i).1.val * k.1.val)
      have hcentral := (Subgroup.mem_center_iff.mp (scalarCentral σ r.val).property) s.val
      change s.val * scalarPoint σ r.val = scalarPoint σ r.val * s.val at hcentral
      rw [hcentral, hreal, ← mul_assoc, ← mul_assoc, scalarPoint_mul_normalized, mul_assoc]
    · exact congrArg (fun x : G₁ × Gf => x.2) h
  refine ⟨i, u, r, fun f => ?_⟩
  calc
    (χ r : ℂ) * f.val.val.val (s.val, g) =
        f.val.val.val (s.val * scalarPoint σ r.val, g) :=
      (D.automorphicPositiveRealScalar_apply C χ f.val r (s.val, g)).symm
    _ = f.val.val.val ((D.rationalDiagonal γ * p).1, (D.rationalDiagonal γ * p).2 * k.2) :=
      congrArg f.val.val.val hpoint
    _ = f.val.val.val (D.rationalDiagonal γ * p) :=
      D.harrisChartForm_finite_mul C χ U f ⟨k.2, hk.2⟩ (D.rationalDiagonal γ * p)
    _ = f.val.val.val p := D.harrisChartForm_rational_mul C χ f.val γ p
    _ = _ := by
      rw [D.harrisAutomorphicChartRestrictionAt_apply, hu, ← _root_.map_mul, MulEquiv.symm_apply_apply]

/-- The restrictions at any family of double-coset representatives determine the fixed-level form. -/
theorem harrisAutomorphicChartFamilyRestriction_injective (U : CompactOpenLevel Gf)
    (b : D.NormalizedChartIndex U → G₁ × Gf)
    (hb : ∀ i, DoubleCoset.mk D.normalizedRationalDiagonal.range
      (D.normalizedLevelOpen U).toSubgroup (b i) = i) :
    Function.Injective (D.harrisAutomorphicChartFamilyRestriction C χ U b) := by
  intro f f' h
  apply Subtype.ext
  apply D.automorphicCharacterNormOneRestriction_injective C χ
  funext x
  obtain ⟨i, u, r, hr⟩ := D.exists_chartValue C χ U b hb x.1 x.2
  have he := congrArg (fun F => (F i).val (leftQuotientMap (D.normalizedChartLatticeAt C U (b i)) u)) h
  exact mul_left_cancel₀ (Units.ne_zero (χ r)) ((hr f).trans (he.trans (hr f').symm))

local notation "compactInclusion" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)

/-- The compact action restricts to right translation in each unitary lattice quotient. -/
theorem harrisAutomorphicChartRestrictionAt_compact (U : CompactOpenLevel Gf)
    (k : Kc) (f : LevelForms(U)) (x : G₁ × Gf) :
    D.harrisAutomorphicChartRestrictionAt C χ U x
        (D.automorphicCharacterLevelKAction C z χ (D.positiveRealScalarStabilizer_commute C)
          U.subgroup (compactInclusion k) f) =
      harrisUnitarySmoothCompactAction n I d (D.normalizedChartLatticeAt C U x) k
        (D.harrisAutomorphicChartRestrictionAt C χ U x f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change f.val.val.val (D.chartRealPoint C (chart x.1.val * j u) * (compactInclusion k).val,
    x.2 * 1) = f.val.val.val (D.chartRealPoint C (chart x.1.val * j (u * k.val)), x.2)
  have hk : (compactInclusion k).val = D.chartRealPoint C (j k.val) := rfl
  rw [mul_one, hk, ← D.chartRealPoint_mul, mul_assoc, ← (j).map_mul]

local notation "τ" => (σ).baseChange ℝ
local notation "ν" => (τ).lieMultiplier D.injective_algebraMap_real
local notation "R" => (ℝ ⊗[ℚ] A)

omit [Module.Finite ℚ A] in
private theorem chart_pointsExp_normOne (X : LinearMap.ker ν) (a : ℝ) :
    chart (D.pointsExp C (a • X.val)) =
      j (harrisUnitaryExp n I d (a • D.normOneRealLieChart C X)) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change D.realMatrixEquiv C (D.realExp C (a • (X.val : R))) =
      NormedSpace.exp (a • (D.normOneRealLieChart C X : M))
    rw [D.realMatrixEquiv_realExp C, map_smul, D.normOneRealLieChart_apply_coe C]
  · apply Units.ext
    have hν : ν (a • X.val) = AlgebraInvolution.lieScalar (a • X.val).property :=
      (τ).lieMultiplier_eq D.injective_algebraMap_real (a • X.val)
        (AlgebraInvolution.add_apply_eq_lieScalar (a • X.val).property)
    rw [map_smul, LinearMap.mem_ker.mp X.property, smul_zero] at hν
    change Real.exp (AlgebraInvolution.lieScalar (a • X.val).property) = 1
    rw [← hν, Real.exp_zero]

/-- Real right derivatives in multiplier-kernel directions commute with chart restriction. -/
theorem harrisAutomorphicChartRestrictionAt_normOneDirectional (U : CompactOpenLevel Gf)
    (X : LinearMap.ker ν) (f : LevelForms(U)) (p : G₁ × Gf) :
    D.harrisAutomorphicChartRestrictionAt C χ U p
        (D.automorphicCharacterLevelLieAction C z χ (D.positiveRealScalarStabilizer_ad C)
          U.subgroup ((1 : ℂ) ⊗ₜ[ℝ] X.val) f) =
      harrisUnitaryRealRightAction (D.normalizedChartLatticeAt C U p) (D.normOneRealLieChart C X)
        (D.harrisAutomorphicChartRestrictionAt C χ U p f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change (D.harrisAutomorphicChartRestrictionAt C χ U p _).val
    (leftQuotientMap (D.normalizedChartLatticeAt C U p) u) = _
  rw [D.harrisAutomorphicChartRestrictionAt_apply, harrisUnitaryRealRightAction_apply]
  have hLie (x : (σ).Points ℝ) :
      (D.automorphicCharacterLevelLieAction C z χ (D.positiveRealScalarStabilizer_ad C)
        U.subgroup ((1 : ℂ) ⊗ₜ[ℝ] X.val) f).val.val.val (x, p.2) =
        D.rightDerivative C X.val (fun y => f.val.val.val (y, p.2)) x := by
    change (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X.val)
      (D.automorphicToSmooth C f.val.val)).val (x, p.2) = _
    rw [D.smoothLie_tmul C, one_smul]
    rfl
  rw [hLie]
  unfold CentralSimpleUnitaryData.rightDerivative harrisUnitaryRealRightDerivative
  congr 1
  funext a
  change f.val.val.val (D.chartRealPoint C (chart p.1.val * j u) * D.pointsExp C (a • X.val),
    p.2) = f.val.val.val (D.chartRealPoint C (chart p.1.val *
      j (u * harrisUnitaryExp n I d (a • D.normOneRealLieChart C X))), p.2)
  rw [(j).map_mul, ← mul_assoc, ← D.chart_pointsExp_normOne C X a,
    D.chartRealPoint_mul C (chart p.1.val * j u)]
  have hExp : D.chartRealPoint C (chart (D.pointsExp C (a • X.val))) = D.pointsExp C (a • X.val) :=
    (chart).symm_apply_apply _
  rw [hExp]

end Langlands.Shimura.CentralSimpleUnitaryData
