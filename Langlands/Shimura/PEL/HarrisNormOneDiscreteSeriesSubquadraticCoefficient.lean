import Langlands.Shimura.PEL.HarrisFinitePartWittCoinvariants
import Langlands.Shimura.PEL.HarrisNormOneCoefficientNonDiscreteVanishingReduction
import Langlands.Shimura.PEL.HarrisNormOneReindexedDifferential
import Langlands.Shimura.Unitary.HarrisBallCoefficientExponentialDecay
import Batteries.Tactic.OpenPrivate

/-! # Subquadratic integrability of Harris discrete-series coefficients -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean Langlands.FiniteVectors
open Langlands.Algebra.RankOneMatrix
open scoped Classical ENNReal InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

open private swapFinite from Langlands.Shimura.PEL.HarrisPacketDecomposition
open private memLp_chartAction_iff from Langlands.Shimura.PEL.HarrisNormOneConstituentAction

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

section Components

variable (P : RealRepresentation.{u,v,w,h} D C)
  (μ : Measure (normOne D.rationalInvolution)) [μ.IsHaarMeasure]

local notation "V" => P.finitePart.toSubmodule

private theorem hasLpCoefficients_of_multiplierOne_of_translate (hU : P.IsUnitaryOnNormOne)
    (p : ℝ≥0∞)
    (hcoeff : ∀ x y : V,
      MemLp (fun g : U => ⟪x.val, P.normOneUnitaryAction g y.val⟫_ℂ) p (μ.comap (U).subtype))
    (t : G₁) (ht : (normOneMultiplier σ t : ℝ) = -1)
    (hfinite : ∀ x : V, ∃ x' : V, x'.val = P.normOneAction t⁻¹ x.val) :
    P.HasLpCoefficients μ p := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  intro x y
  let f : G₁ → ℂ := fun g => ⟪x.val, P.normOneAction g y.val⟫_ℂ
  have h₁ : MemLp f p (μ.restrict U) := (memLp_comap_normOneUnitary_iff σ μ).mp (hcoeff x y)
  have hs : MeasurableSet (U : Set G₁) := (isOpen_normOneUnitary σ).measurableSet
  have hpre : (fun g : G₁ => t * g) ⁻¹' (U : Set G₁)ᶜ = U := by
    ext g
    change (¬ normOneMultiplier σ (t * g) = 1) ↔ normOneMultiplier σ g = 1
    simp only [← Units.val_eq_one, map_mul, Units.val_mul, ht]
    rcases normOneMultiplier_eq_one_or_neg_one σ g with hg | hg <;> rw [hg] <;> norm_num
  have hμ : (μ.restrict U).map (fun g => t * g) = μ.restrict (U : Set G₁)ᶜ := by
    have hm := measurePreserving_mul_left μ t
    calc
      _ = (μ.restrict ((fun g : G₁ => t * g) ⁻¹' (U : Set G₁)ᶜ)).map (fun g => t * g) := by
        rw [hpre]
      _ = (μ.map (fun g : G₁ => t * g)).restrict (U : Set G₁)ᶜ :=
        (Measure.restrict_map hm.measurable hs.compl).symm
      _ = _ := by rw [hm.map_eq]
  obtain ⟨x', hx'⟩ := hfinite x
  have hcomp : f ∘ (fun g => t * g) = fun g => ⟪x'.val, P.normOneAction g y.val⟫_ℂ := by
    funext g
    have hinv : P.normOneAction t x'.val = x.val := by
      rw [hx', ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    calc
      f (t * g) = ⟪P.normOneAction t x'.val, P.normOneAction t (P.normOneAction g y.val)⟫_ℂ := by
        change ⟪x.val, P.normOneAction (t * g) y.val⟫_ℂ = _
        rw [hinv, map_mul, mul_apply_eq_comp]
      _ = _ := hU t _ _
  have h₂ : MemLp f p (μ.restrict (U : Set G₁)ᶜ) := by
    rw [← hμ]
    apply ((measurableEmbedding_mulLeft t).memLp_map_measure_iff (g := f)).mpr
    rw [hcomp]
    exact (memLp_comap_normOneUnitary_iff σ μ).mp (hcoeff x' y)
  rw [← μ.restrict_add_restrict_compl hs]
  exact h₁.add_measure h₂

private theorem hasLpCoefficients_of_multiplierOne_rankTwo
    {D₂ : CentralSimpleUnitaryData E F A 2}
    {C₂ : HarrisSignatureCharts D₂.toSecondKindInvolution 2 Φ}
    (P₂ : RealRepresentation.{u,v,w,h} D₂ C₂)
    (μ : Measure (normOne D₂.rationalInvolution)) [μ.IsHaarMeasure]
    (hU : P₂.IsUnitaryOnNormOne) (hone : ∀ τ : (E →+* ℝ), τ = C₂.distinguished)
    (p : ℝ≥0∞)
    (hcoeff : ∀ x y : P₂.finitePart.toSubmodule,
      MemLp (fun g : normOneUnitary D₂.rationalInvolution =>
        ⟪x.val, P₂.normOneUnitaryAction g y.val⟫_ℂ) p
        (μ.comap (normOneUnitary D₂.rationalInvolution).subtype)) :
    P₂.HasLpCoefficients μ p := by
  let σ₂ := D₂.rationalInvolution
  let s := HarrisRankTwo.swapPoint D₂ C₂ hone
  let t : normOne σ₂ := ⟨s, by
    change (multiplier σ₂ s) ^ 2 = 1
    rw [show multiplier σ₂ s = -1 from HarrisRankTwo.swapPoint_multiplier D₂ C₂ hone]
    simp⟩
  apply hasLpCoefficients_of_multiplierOne_of_translate D₂ C₂ P₂ μ hU p hcoeff t rfl
  intro x
  refine ⟨swapFinite P₂ hone x, ?_⟩
  change P₂.action s x.val = P₂.action s⁻¹ x.val
  rw [HarrisRankTwo.swapPoint_inv]

private theorem hasLpCoefficients_of_multiplierOne (hU : P.IsUnitaryOnNormOne)
    (p : ℝ≥0∞)
    (hcoeff : ∀ x y : V,
      MemLp (fun g : U => ⟪x.val, P.normOneUnitaryAction g y.val⟫_ℂ) p (μ.comap (U).subtype)) :
    P.HasLpCoefficients μ p := by
  let : Module.Finite ℚ A := D.finite_rat
  by_cases hr : 3 ≤ n ∨ ∃ τ : I, τ ≠ d
  · have htop : (U : Set G₁) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      change normOneMultiplier σ g = 1
      apply Units.val_eq_one.mp
      have hpos := D.realMultiplier_positive C hr g.val
      rcases normOneMultiplier_eq_one_or_neg_one σ g with h | h
      · exact h
      · change 0 < (normOneMultiplier σ g : ℝ) at hpos
        linarith
    intro x y
    let f : G₁ → ℂ := fun g => ⟪x.val, P.normOneAction g y.val⟫_ℂ
    have hx : MemLp f p (μ.restrict U) := (memLp_comap_normOneUnitary_iff σ μ).mp (hcoeff x y)
    change MemLp f p μ
    rwa [htop, Measure.restrict_univ] at hx
  · have hn : n = 2 := by
      have hn' := D.rank_gt_one
      have hlt : ¬3 ≤ n := fun h => hr (Or.inl h)
      omega
    subst n
    exact hasLpCoefficients_of_multiplierOne_rankTwo P μ hU
      (fun τ => not_not.mp (fun h => hr (Or.inr ⟨τ, h⟩))) p hcoeff

end Components

section RadialHaar

variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J] {d₀ : J}
  {X M : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [AddCommGroup M] [Module ℂ M]

local notation "H" => HarrisUnitaryGroup (r + 2) J d₀
local notation "K" => harrisUnitaryCompact (r + 2) J d₀
local notation "boost" => harrisBallBoost J d₀ r

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) J d₀)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) J d₀)]
  (ν : Measure (HarrisUnitaryGroup (r + 2) J d₀)) [ν.IsHaarMeasure]
  (R : HarrisUnitaryGroup (r + 2) J d₀ →* (X →L[ℂ] X)) (i : M →ₗ[ℂ] X)
  (π : HarrisLieAlgebra (r + 2) J →ₗ⁅ℂ⁆ Module.End ℂ M)

local notation "κ" => normCompactRepresentation K R

private theorem exists_subquadratic_haar
    [FiniteDimensional ℂ (M ⧸ positiveCoinvariantSpan (π.comp (harrisWittLie d₀ r)))]
    (hR : IsContinuousRepresentation R)
    (hunit : ∀ g x y, inner ℂ (R g x) (R g y) = inner ℂ x y)
    (hd : HarrisUnitaryDifferentiates R i π)
    (hi : ∀ x, IsFiniteVector κ (i x))
    (hsurj : ∀ x, IsFiniteVector κ x → ∃ z, i z = x)
    (hL2 : ∀ x y, IsFiniteVector κ x → IsFiniteVector κ y →
      MemLp (fun g : H => ⟪x, R g y⟫_ℂ) 2 ν) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ ∀ x y, IsFiniteVector κ x → IsFiniteVector κ y →
      MemLp (fun g : H => ⟪x, R g y⟫_ℂ) (ENNReal.ofReal p) ν := by
  have hcurve (y : X) : Continuous (fun t => R (boost t) y) :=
    hR.comp (continuous_harrisBallBoost.prodMk continuous_const)
  have hradial (x y : M) : MemLp (fun t => harrisBallCoefficient R i t x y) 2
      (harrisBallRadialMeasure (r + 1)) := by
    have hh := (memLp_compactFiniteCoefficients_iff_harrisBallBoost ν R hR hunit
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp hL2 (i x) (i y) (hi x) (hi y)
    exact hh.congr_norm ((hcurve (i y)).inner continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => norm_inner_symm (i x) (R (boost t) (i y)))
  obtain ⟨p, hp₁, hp₂, hradial'⟩ :=
    exists_memLp_subquadratic_harrisBallCoefficient R i π hunit hd hradial
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp₁)).ne'
  refine ⟨p, hp₁, hp₂, (memLp_compactFiniteCoefficients_iff_harrisBallBoost ν R hR hunit
    hp₀ ENNReal.ofReal_ne_top).mpr ?_⟩
  intro x y hx hy
  obtain ⟨x', rfl⟩ := hsurj x hx
  obtain ⟨y', rfl⟩ := hsurj y hy
  exact (hradial' x' y').congr_norm
    (continuous_const.inner (hcurve (i y'))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => norm_inner_symm (R (boost t) (i y')) (i x'))

end RadialHaar

section Chart

variable {r : ℕ} (D₁ : CentralSimpleUnitaryData E F A (r + 2))
  (C₁ : HarrisSignatureCharts D₁.toSecondKindInvolution (r + 2) Φ)

local notation "n₁" => (r + 2 : ℕ)
local notation "d₁" => C₁.distinguished
local notation "σ₁" => D₁.rationalInvolution
local notation "G₀" => AlgebraInvolution.Points σ₁ ℝ
local notation "U₁" => normOneUnitary σ₁

set_option maxHeartbeats 1500000 in
private theorem harrisSubquadraticCoefficients_rankOne
    (χ : Subgroup.center G₀ →* ℂˣ) (μ : Measure (normOne σ₁)) [μ.IsHaarMeasure]
    (P : RealRepresentation.{u,v,w,h} D₁ C₁)
    (hP : P.IsDiscreteSeries μ) (hχ : HasCentralCharacter σ₁ P.linearAction χ) :
    ∃ p : ℝ, 1 < p ∧ p < 2 ∧ P.HasLpCoefficients μ (ENNReal.ofReal p) := by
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
  let H := HarrisUnitaryGroup n₁ I d₁
  let H' := HarrisUnitaryGroup n₁ (Fin (Fintype.card I)) (e d₁)
  let K' := harrisUnitaryCompact n₁ (Fin (Fintype.card I)) (e d₁)
  let κ := normCompactRepresentation K' R
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace H' := borel H'
  let : BorelSpace H' := ⟨rfl⟩
  let μU := μ.comap (U₁).subtype
  let η := Measure.map (D₁.harrisNormOneGroupChart C₁) μU
  let : η.IsHaarMeasure := RealRepresentation.NormOneUnitarySubspace.isHaarMeasure_chart μ
  let eH := harrisUnitaryReindex (n := n₁) e d₁
  let ν := Measure.map eH η
  let : ν.IsHaarMeasure := eH.toMulEquiv.isHaarMeasure_map η eH.continuous eH.symm.continuous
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
    apply (X.memLp_reindexedChartAction_iff e η 2 x y).mpr
    exact X.memLp_chartAction_of_hasLpCoefficients hχ μ 2 hP.2 x y
      ((X.isFiniteVector_reindexedChartAction_iff e x).mp hx)
      ((X.isFiniteVector_reindexedChartAction_iff e y).mp hy)
  have hsurj (x : X.carrier) (hx : IsFiniteVector κ x) : ∃ z : M, j z = x := by
    refine ⟨⟨x.val, (X.isFiniteVector_chartAction_iff hχ x).mp
      ((X.isFiniteVector_reindexedChartAction_iff e x).mp hx)⟩, Subtype.ext rfl⟩
  obtain ⟨p, hp₁, hp₂, hchart⟩ := exists_subquadratic_haar ν R j π hR hunit hd hj hsurj hL2
  let q := ENNReal.ofReal p
  refine ⟨p, hp₁, hp₂, hasLpCoefficients_of_multiplierOne D₁ C₁ P μ hP.1 q fun x y => ?_⟩
  have hH := (X.memLp_reindexedChartAction_iff e η q (j x) (j y)).mp (hchart (j x) (j y) (hj x) (hj y))
  exact (memLp_chartAction_iff X μU q (j x) (j y)).mp hH

end Chart

theorem harrisNormOneDiscreteSeriesSubquadraticCoefficient :
    HarrisNormOneDiscreteSeriesSubquadraticCoefficientStatement.{u,v,w,h} D C := by
  intro χ μ hμ P hP hχ
  let : μ.IsHaarMeasure := hμ
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by have := D.rank_gt_one; omega⟩
  subst n
  exact harrisSubquadraticCoefficients_rankOne D C χ μ P hP hχ

end Langlands.Shimura.KottwitzReal
