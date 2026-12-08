import Langlands.Shimura.PEL.HarrisFinitePartWittCoinvariants
import Langlands.Shimura.PEL.HarrisNormOneReindexedDifferential
import Langlands.Shimura.Unitary.HarrisBallCoefficientHeightDecay
import Batteries.Tactic.OpenPrivate

/-! # Strict pointwise height decay on the Harris norm-one slice -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Algebra.RankOneMatrix
open scoped Classical ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open private swapFinite from Langlands.Shimura.PEL.HarrisPacketDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "U" => normOneUnitary σ

local notation "height" => fun g => ∑ i, ∑ j, ‖pointMatrices D C g d i j‖ ^ 2
local notation "power" => fun η : ℝ => -((((n : ℝ) - 1) + η) / 2)

/-- In the Hilbert realization of a discrete series with central character, the
squared Hilbert–Schmidt height at the distinguished place gives a pointwise
decay exponent strictly beyond `-(n-1)/2`, common to all compact-finite pairs. -/
def HarrisNormOneDiscreteSeriesHeightDecayStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    P.IsDiscreteSeries μ → HasCentralCharacter σ P.linearAction χ →
    ∃ η : ℝ, 0 < η ∧ ∀ x y : P.finitePart.toSubmodule,
      ∃ B : ℝ, 0 < B ∧ ∀ g : G₁,
        ‖inner ℂ x.val (P.action g.val y.val)‖ ≤ B * (height g.val) ^ (power η)

private theorem memLp_harrisBallCoefficient_of_regular_action
    {r : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d₀ : J}
    {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [AddCommGroup M] [Module ℂ M]
    [MeasurableSpace (HarrisUnitaryGroup (r + 2) J d₀)]
    [BorelSpace (HarrisUnitaryGroup (r + 2) J d₀)]
    (ν : Measure (HarrisUnitaryGroup (r + 2) J d₀)) [ν.IsHaarMeasure]
    (R : HarrisUnitaryGroup (r + 2) J d₀ →* (X →L[ℂ] X)) (i : M →ₗ[ℂ] X)
    (hR : IsContinuousRepresentation R)
    (hunit : ∀ g x y, inner ℂ (R g x) (R g y) = inner ℂ x y)
    (hi : ∀ x, IsFiniteVector (normCompactRepresentation (harrisUnitaryCompact (r + 2) J d₀) R) (i x))
    (hL2 : ∀ x y, IsFiniteVector (normCompactRepresentation (harrisUnitaryCompact (r + 2) J d₀) R) x →
      IsFiniteVector (normCompactRepresentation (harrisUnitaryCompact (r + 2) J d₀) R) y →
      MemLp (fun g => ⟪x, R g y⟫_ℂ) 2 ν)
    (x y : M) : MemLp (fun t => harrisBallCoefficient R i t x y) 2
      (harrisBallRadialMeasure (r + 1)) := by
  have hcurve : Continuous (fun t => R (harrisBallBoost J d₀ r t) (i y)) :=
    hR.comp (continuous_harrisBallBoost.prodMk continuous_const)
  have hh := (memLp_compactFiniteCoefficients_iff_harrisBallBoost ν R hR hunit
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hL2 (i x) (i y) (hi x) (hi y)
  exact hh.congr_norm (hcurve.inner continuous_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => norm_inner_symm (i x) (R (harrisBallBoost J d₀ r t) (i y)))

set_option maxHeartbeats 1500000 in
private theorem multiplierOne_height_decay {r : ℕ} (D₁ : CentralSimpleUnitaryData E F A (r + 2))
    (C₁ : HarrisSignatureCharts D₁.toSecondKindInvolution (r + 2) Φ)
    (χ : Subgroup.center (AlgebraInvolution.Points D₁.rationalInvolution ℝ) →* ℂˣ)
    (μ : Measure (normOne D₁.rationalInvolution)) [μ.IsHaarMeasure]
    (P : RealRepresentation.{u,v,w,h} D₁ C₁)
    (hP : P.IsDiscreteSeries μ) (hχ : HasCentralCharacter D₁.rationalInvolution P.linearAction χ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : P.finitePart.toSubmodule,
      ∃ B : ℝ, 0 < B ∧ ∀ g : normOneUnitary D₁.rationalInvolution,
        ‖inner ℂ x.val (P.normOneUnitaryAction g y.val)‖ ≤
          B * (∑ i, ∑ j, ‖pointMatrices D₁ C₁ g.val.val C₁.distinguished i j‖ ^ 2) ^
            (-(((r : ℝ) + 1 + η) / 2)) := by
  let : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let X : P.NormOneUnitarySubspace :=
    ⟨⊤, by simp only [Submodule.top_coe, isClosed_univ], fun _ _ _ => Submodule.mem_top⟩
  let M := P.finitePart.toSubmodule
  let f : M →ₗ[ℂ] (X.finiteSubrepresentation hχ hP.1).toSubmodule :=
    { toFun := fun x => ⟨x, Submodule.mem_top⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let j := (X.chartFiniteInclusion hχ hP.1).comp f
  let R := X.reindexedChartAction e
  let d₁ := C₁.distinguished
  let H := HarrisUnitaryGroup (r + 2) I d₁
  let H' := HarrisUnitaryGroup (r + 2) (Fin (Fintype.card I)) (e d₁)
  let K' := harrisUnitaryCompact (r + 2) (Fin (Fintype.card I)) (e d₁)
  let κ := normCompactRepresentation K' R
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace H' := borel H'
  let : BorelSpace H' := ⟨rfl⟩
  let μU := μ.comap (normOneUnitary D₁.rationalInvolution).subtype
  let θ := Measure.map (D₁.harrisNormOneGroupChart C₁) μU
  let : θ.IsHaarMeasure := RealRepresentation.NormOneUnitarySubspace.isHaarMeasure_chart μ
  let eH := harrisUnitaryReindex (n := r + 2) e d₁
  let ν := Measure.map eH θ
  let : ν.IsHaarMeasure := eH.toMulEquiv.isHaarMeasure_map θ eH.continuous eH.symm.continuous
  let π := harrisReindexedLieAction D₁ C₁ e P.lie
  let : FiniteDimensional ℂ (M ⧸ positiveCoinvariantSpan (π.comp (harrisWittLie (e d₁) r))) :=
    harrisFinitePartWittCoinvariants D₁ C₁ e P χ hP.1 hχ
  have hR := X.continuous_reindexedChartAction e
  have hunit := X.reindexedChartAction_unitary e hP.1
  have hd : HarrisUnitaryDifferentiates R j π :=
    X.differentiates_reindexedChartAction_of_finiteLie e hχ hP.1 f P.lie
      (fun _ _ => Subtype.ext rfl)
  have hj (x : M) : IsFiniteVector κ (j x) :=
    X.chartFiniteMap_isFiniteVector e hχ hP.1 f x
  have hL2 : ∀ x y : X.carrier, IsFiniteVector κ x → IsFiniteVector κ y →
      MemLp (fun g : H' => ⟪x, R g y⟫_ℂ) 2 ν := by
    intro x y hx hy
    apply (X.memLp_reindexedChartAction_iff e θ 2 x y).mpr
    exact X.memLp_chartAction_of_hasLpCoefficients hχ μ 2 hP.2 x y
      ((X.isFiniteVector_reindexedChartAction_iff e x).mp hx)
      ((X.isFiniteVector_reindexedChartAction_iff e y).mp hy)
  have hsurj (x : X.carrier) (hx : IsFiniteVector κ x) : ∃ z : M, j z = x := by
    refine ⟨⟨x.val, (X.isFiniteVector_chartAction_iff hχ x).mp
      ((X.isFiniteVector_reindexedChartAction_iff e x).mp hx)⟩, Subtype.ext rfl⟩
  have hradial := memLp_harrisBallCoefficient_of_regular_action ν R j hR hunit hj hL2
  obtain ⟨η, hη, hb⟩ := harrisBallCoefficientHeightDecay R j π hunit hd hsurj hradial
  refine ⟨η, hη, fun x y => ?_⟩
  obtain ⟨B, hB, hBound⟩ := hb (j x) (j y) (hj x) (hj y)
  refine ⟨B, hB, fun g => ?_⟩
  let g' := eH (D₁.harrisNormOneGroupChart C₁ g)
  have hact : ((R g' (j y) : X.carrier) : P.Space) = P.normOneUnitaryAction g y.val := by
    change (X.chartAction (eH.symm g') (j y) : P.Space) = _
    rw [X.chartAction_coe]
    simp [g']
    rfl
  have hmat : harrisUnitaryMatrix g' (e d₁) = pointMatrices D₁ C₁ g.val.val d₁ := by
    change (D₁.harrisNormOneGroupChart C₁ g).val.val (e.symm (e d₁)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h := hBound g'
  rw [hmat, harrisRankOneSquaredHeight] at h
  simp_rw [Complex.normSq_eq_norm_sq] at h
  change ‖inner ℂ (j x : X.carrier).val (R g' (j y)).val‖ ≤ _ at h
  rw [hact] at h
  exact h

private theorem swap_height_rankTwo (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i, ∑ j, ‖((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * M) i j‖ ^ 2) =
      ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]
  congr 1 <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
private theorem full_height_decay_rankTwo
    {D₂ : CentralSimpleUnitaryData E F A 2}
    {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
    (P : RealRepresentation.{u,v,w,h} D₂ C₂) (hunit : P.IsUnitaryOnNormOne)
    (hone : ∀ τ : (E →+* ℝ), τ = C₂.distinguished) (q : ℝ)
    (hb : ∀ x y : P.finitePart.toSubmodule, ∃ B : ℝ, 0 < B ∧
      ∀ g : normOneUnitary D₂.rationalInvolution,
        ‖inner ℂ x.val (P.normOneUnitaryAction g y.val)‖ ≤
          B * (∑ i, ∑ j, ‖pointMatrices D₂ C₂ g.val.val C₂.distinguished i j‖ ^ 2) ^ q) :
    ∀ x y : P.finitePart.toSubmodule, ∃ B : ℝ, 0 < B ∧
      ∀ g : normOne D₂.rationalInvolution,
        ‖inner ℂ x.val (P.action g.val y.val)‖ ≤
          B * (∑ i, ∑ j, ‖pointMatrices D₂ C₂ g.val C₂.distinguished i j‖ ^ 2) ^ q := by
  let σ₂ := D₂.rationalInvolution
  let s := HarrisRankTwo.swapPoint D₂ C₂ hone
  let t : normOne σ₂ := ⟨s, by
    change (multiplier σ₂ s) ^ 2 = 1
    rw [HarrisRankTwo.swapPoint_multiplier D₂ C₂ hone]
    simp⟩
  have ht : (normOneMultiplier σ₂ t : ℝ) = -1 := by
    have ht' : normOneMultiplier σ₂ t = -1 := HarrisRankTwo.swapPoint_multiplier D₂ C₂ hone
    rw [ht', Units.val_neg, Units.val_one]
  have hs : pointMatrices D₂ C₂ s C₂.distinguished = !![0, 1; 1, 0] := by
    change (D₂.realMatrixEquiv C₂ ((D₂.realMatrixEquiv C₂).symm _)) C₂.distinguished = _
    rw [(D₂.realMatrixEquiv C₂).apply_symm_apply]
    change HarrisRankTwo.raisingMatrix + HarrisRankTwo.loweringMatrix = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [HarrisRankTwo.raisingMatrix, HarrisRankTwo.loweringMatrix]
  intro x y
  let x' := swapFinite P hone x
  obtain ⟨B, hB, hBd⟩ := hb x y
  obtain ⟨B', hB', hBd'⟩ := hb x' y
  refine ⟨B + B', add_pos hB hB', fun g => ?_⟩
  rcases normOneMultiplier_eq_one_or_neg_one σ₂ g with hg | hg
  · exact (hBd ⟨g, Units.val_eq_one.mp hg⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB'.le)
        (Real.rpow_nonneg (by positivity) _))
  · let g' : normOneUnitary σ₂ := ⟨t⁻¹ * g, Units.val_eq_one.mp (by
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, ht, hg]
      norm_num)⟩
    have hg' : t * g'.val = g := mul_inv_cancel_left t g
    have hx : P.normOneAction t x'.val = x.val := by
      change P.action s (P.action s x.val) = x.val
      have h := mul_inv_cancel s
      rw [HarrisRankTwo.swapPoint_inv] at h
      rw [← mul_apply_eq_comp, ← map_mul, h, map_one, one_apply_eq_self]
    have hinner : inner ℂ x.val (P.action g.val y.val) =
        inner ℂ x'.val (P.normOneUnitaryAction g' y.val) := by
      calc
        _ = inner ℂ (P.normOneAction t x'.val) (P.normOneAction t (P.normOneUnitaryAction g' y.val)) := by
          rw [hx, ← hg']
          change inner ℂ x.val (P.normOneAction (t * g'.val) y.val) =
            inner ℂ x.val (P.normOneAction t (P.normOneAction g'.val y.val))
          rw [map_mul, mul_apply_eq_comp]
        _ = _ := hunit t _ _
    have hm : pointMatrices D₂ C₂ g.val C₂.distinguished =
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
          pointMatrices D₂ C₂ g'.val.val C₂.distinguished := by
      rw [← hg']
      change pointMatrices D₂ C₂ (s * g'.val.val) C₂.distinguished = _
      rw [pointMatrices_mul, Pi.mul_apply, hs]
    have hH : (∑ i, ∑ j, ‖pointMatrices D₂ C₂ g.val C₂.distinguished i j‖ ^ 2) =
        ∑ i, ∑ j, ‖pointMatrices D₂ C₂ g'.val.val C₂.distinguished i j‖ ^ 2 := by
      rw [hm, swap_height_rankTwo]
    rw [hinner, hH]
    exact (hBd' g').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
      (Real.rpow_nonneg (by positivity) _))

theorem harrisNormOneDiscreteSeriesHeightDecay :
    HarrisNormOneDiscreteSeriesHeightDecayStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hP hχ
  let : μ.IsHaarMeasure := hμ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by have := D.rank_gt_one; omega⟩
  subst n
  obtain ⟨η, hη, hb⟩ := multiplierOne_height_decay D C χ μ P hP hχ
  refine ⟨η, hη, ?_⟩
  have hpow : -((((↑(r + 2) : ℝ) - 1) + η) / 2) = -(((r : ℝ) + 1 + η) / 2) := by
    push_cast
    ring
  dsimp only
  rw [hpow]
  by_cases hr : 3 ≤ r + 2 ∨ ∃ τ : I, τ ≠ C.distinguished
  · intro x y
    obtain ⟨B, hB, hBd⟩ := hb x y
    refine ⟨B, hB, fun g => ?_⟩
    have hg : normOneMultiplier D.rationalInvolution g = 1 := by
      apply Units.val_eq_one.mp
      have hpos := D.realMultiplier_positive C hr g.val
      rcases normOneMultiplier_eq_one_or_neg_one D.rationalInvolution g with h | h
      · exact h
      · change 0 < (normOneMultiplier D.rationalInvolution g : ℝ) at hpos
        linarith
    exact hBd ⟨g, hg⟩
  · have hr0 : r = 0 := by omega
    subst r
    exact full_height_decay_rankTwo P hP.1
      (fun τ => not_not.mp fun ht => hr (Or.inr ⟨τ, ht⟩)) _ hb

end Langlands.Shimura.KottwitzReal
