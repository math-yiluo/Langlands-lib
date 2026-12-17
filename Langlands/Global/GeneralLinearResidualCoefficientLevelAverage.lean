import Langlands.Automorphic.GeneralLinearBlockCompactSlices
import Langlands.Automorphic.CuspidalLeviCoefficientTensor
import Langlands.Automorphic.CuspidalL2.Basics
import Langlands.Representation.Archimedean.RealInductionStagesFamily

/-! # Compact averages of translates of a cuspidal coefficient -/
noncomputable section
open NumberField MeasureTheory Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
namespace Langlands.Global.GeneralLinearResidual
open Automorphic Automorphic.DiscreteHeckeIsolation Langlands.CompactRepresentativeWeights
open Langlands.Analysis Langlands.FiniteVectors
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "n" => (r + 1)
local notation "A" => AdelicGL F n
local notation "K" => standardInfiniteCompact F n

/-- A joint test on the finite level and the infinite compact. -/
def levelCompactPoint (L : OpenSubgroup (FiniteAdelicGL F (r + 1))) (z : L × K) : A :=
  AdelicGL.ofFinite F n z.1.val * AdelicGL.ofInfinite F n z.2.val

theorem continuous_levelCompactPoint (L : OpenSubgroup (FiniteAdelicGL F (r + 1))) :
    Continuous (levelCompactPoint L) :=
  ((AdelicGL.ofFinite F n).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((AdelicGL.ofInfinite F n).continuous.comp (continuous_subtype_val.comp continuous_snd))

variable (L : OpenSubgroup (FiniteAdelicGL F (r + 1))) [CompactSpace L]
local instance levelGroup : IsTopologicalGroup L := inferInstanceAs (IsTopologicalGroup L.toSubgroup)
local instance levelMeasurable : MeasurableSpace L := borel _
local instance levelBorel : BorelSpace L := ⟨rfl⟩
local notation "μ" => compactProbabilityHaar L
local notation "ν" => compactProbabilityHaar K

/-- The finite level is averaged with mass one. The infinite compact carries
an additional weight. -/
def levelCompactAverage (w : C(standardInfiniteCompact F (r + 1), ℂ)) (f : A → ℂ) (g : A) : ℂ :=
  ∫ z : L × K, w z.2 * f (g * levelCompactPoint L z) ∂((μ).prod ν)

theorem integrable_levelCompactAverage (w : C(standardInfiniteCompact F (r + 1), ℂ))
    {f : A → ℂ} (hf : Continuous f) (g : A) :
    Integrable (fun z : L × K => w z.2 * f (g * levelCompactPoint L z)) ((μ).prod ν) :=
  ((w.continuous.comp continuous_snd).mul (hf.comp
    (continuous_const.mul (continuous_levelCompactPoint L)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

variable [CompactSpace (AdeleQuotient F)] (S : CuspidalOperatorRealization F r)
local notation "E" => S.realization.coefficientEvaluation F

/-- Allow arbitrary right translates, including those moving the infinite compact type. -/
def translatedCoefficientSpan : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range fun p : S.Space × A => fun g => E p.1 (g * p.2))

theorem continuous_of_mem_translatedCoefficientSpan {f : A → ℂ}
    (hf : f ∈ translatedCoefficientSpan S) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, rfl⟩ := h
    exact (ContinuousRationalFunctions.continuous_evaluate F n (S.realization.toContinuous p.1)).comp
      (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h => exact continuous_const.smul h

private theorem finiteAverage_mem (v : S.Space) :
    (fun g => ∫ l : L, E v (g * AdelicGL.ofFinite F n l.val) ∂μ) ∈ LinearMap.range E := by
  let a : L → S.Space := fun l => S.realization.finiteRepresentation l.val v
  obtain ⟨U, hU⟩ := S.realization.finiteRepresentation_isSmooth v
  have hloc : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have hc : Continuous (fun y : L => x.val⁻¹ * y.val) := continuous_const.mul continuous_subtype_val
    have hm : x.val⁻¹ * x.val ∈ (U : Set (FiniteAdelicGL F n)) := by simp
    filter_upwards [hc.continuousAt (U.isOpen.mem_nhds hm)] with y hy
    have he : S.realization.finiteRepresentation (x.val⁻¹ * y.val) v = v := hU ⟨_, hy⟩
    have := congrArg (S.realization.finiteRepresentation x.val) he
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at this
    exact this
  let W := Submodule.span ℂ (Set.range (E ∘ a))
  have hfin : (Set.range (E ∘ a)).Finite := by
    rw [Set.range_comp]
    exact hloc.range_finite.image _
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hfin
  have hW : W ≤ LinearMap.range E := Submodule.span_le.mpr (by
    rintro _ ⟨l, rfl⟩
    exact ⟨a l, rfl⟩)
  apply hW
  apply Langlands.Archimedean.InductionStages.integral_mem μ W
    (w := fun l g => E v (g * AdelicGL.ofFinite F n l.val))
  · intro l
    apply Submodule.subset_span
    refine ⟨l, ?_⟩
    funext g
    rfl
  · intro g
    exact ((ContinuousRationalFunctions.continuous_evaluate F n (S.realization.toContinuous v)).comp
      (continuous_const.mul ((AdelicGL.ofFinite F n).continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private theorem coefficient_finite (b : FiniteAdelicGL F (r + 1)) (v : S.Space) (g : A) :
    E (S.realization.finiteRepresentation b v) g = E v (g * AdelicGL.ofFinite F n b) := rfl

private theorem coefficient_apply (v : S.Space) (g : A) :
    E v g = ContinuousRationalFunctions.evaluate F n (S.realization.toContinuous v) g := rfl

private theorem levelCompactAverage_generator (hS : IsTrivialOnSplitCentre S)
    (w : C(standardInfiniteCompact F (r + 1), ℂ)) (hw : w ∈ finiteWeights)
    (v : S.Space) (y : A) :
    levelCompactAverage L w (fun g => E v (g * y)) ∈ LinearMap.range E := by
  let b := AdelicGL.finite F n y
  let a := AdelicGL.infinite F n y
  let v₀ := S.realization.finiteRepresentation b v
  obtain ⟨_, _, h⟩ := exists_adelicTranslateSpan F r S hS v₀ w hw
  obtain ⟨v', _, he⟩ := h a
  have hy : y = AdelicGL.ofInfinite F n a * AdelicGL.ofFinite F n b :=
    AdelicGL.eq_ofInfinite_mul_ofFinite F n y
  have hc : Continuous (fun g => E v (g * y)) :=
    (ContinuousRationalFunctions.continuous_evaluate F n (S.realization.toContinuous v)).comp
      (continuous_id.mul continuous_const)
  suffices levelCompactAverage L w (fun g => E v (g * y)) =
      (fun g => ∫ l : L, E v' (g * AdelicGL.ofFinite F n l.val) ∂μ) by
    rw [this]
    exact finiteAverage_mem L S v'
  funext g
  unfold levelCompactAverage
  rw [integral_prod _ (integrable_levelCompactAverage L w hc g)]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  dsimp only
  rw [coefficient_apply, he]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [show (g * levelCompactPoint L (l, k)) * y =
      (g * AdelicGL.ofFinite F n l.val * AdelicGL.ofInfinite F n (k.val * a)) *
        AdelicGL.ofFinite F n b by
          conv_lhs => rw [hy]
          simp only [levelCompactPoint, map_mul, mul_assoc]]
  rw [← coefficient_finite, coefficient_apply]

/-- A compact test with a representative infinite weight takes every finite
linear combination of right translates back into the realized coefficient space. -/
theorem levelCompactAverage_mem (hS : IsTrivialOnSplitCentre S)
    (w : C(standardInfiniteCompact F (r + 1), ℂ)) (hw : w ∈ finiteWeights)
    {f : A → ℂ} (hf : f ∈ translatedCoefficientSpan S) :
    levelCompactAverage L w f ∈ LinearMap.range E := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨v,y⟩, rfl⟩ := h
    exact levelCompactAverage_generator L S hS w hw v y
  | zero =>
    rw [show levelCompactAverage L w 0 = 0 by funext g; simp [levelCompactAverage]]
    exact Submodule.zero_mem _
  | add f g hf hg ihf ihg =>
    have he : levelCompactAverage L w (f + g) = levelCompactAverage L w f + levelCompactAverage L w g := by
      funext x
      simp only [levelCompactAverage, Pi.add_apply, mul_add]
      exact integral_add
        (integrable_levelCompactAverage L w (continuous_of_mem_translatedCoefficientSpan S hf) x)
        (integrable_levelCompactAverage L w (continuous_of_mem_translatedCoefficientSpan S hg) x)
    rw [he]
    exact Submodule.add_mem _ ihf ihg
  | smul c f _ ih =>
    have he : levelCompactAverage L w (c • f) = c • levelCompactAverage L w f := by
      funext x
      simp only [levelCompactAverage, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm _ _ _)
    rw [he]
    exact Submodule.smul_mem _ c ih

end Langlands.Global.GeneralLinearResidual
