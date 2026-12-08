import Langlands.Representation.Shahidi.LeviCoefficientIntertwining
import Langlands.Representation.Shahidi.LeviJacquetAnalytic
import Langlands.Representation.Shahidi.LeviJacquetFlatTruncation
import Langlands.Representation.NormalizedIntertwining.AdjacentSliceComparison
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.LocalFactor.BrauerKernel.Determinant

/-! # The regular swapped Jacquet value in the compact model -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg NormalizedIntertwining
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

set_option maxHeartbeats 850000 in
private theorem inducedEval_extendParameter_shift_of_norm_eq_one
    {N : ℕ} {S : BlockShape N} (σ : Blocks.{uF, uV} T S)
    {u : Fin S.length → ℂ} (v : induced T S σ u) (t : Fin S.length → ℂ) (c : ℂ)
    (g : GeneralLinear N F.Carrier) (hg : (T).determinantNorm N g = 1) :
    inducedEval (extendParameter v (fun i => t i + c)) g =
      inducedEval (extendParameter v t) g := by
  have he : inducedCenterShiftEquiv (π := σ) t c (extendParameter v t) =
      extendParameter v (fun i => t i + c) := by
    apply compactRestriction_injective (fun i => t i + c)
    rw [compactRestriction_centerShift, compactRestriction_extendParameter v t,
      compactRestriction_extendParameter v (fun i => t i + c)]
  rw [← he, inducedEval_centerShift, (T).determinantComplexPower_apply, hg]
  simp

variable (m n : ℕ)
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "C" => permutedShape D τ
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "πBA" => permutedBlocks (B := D) τ πAB
local notation "activeTarget" => fun s : ℂ => adjacentSlice (1 : Fin 2) (fun _ => s)
local notation "balancedTarget" => fun s : ℂ =>
  permutedParameter (B := D) τ (balancedTwoBlockParameter s)
local notation "E" => balancedShahidiTargetEquiv T ha hb A B
local notation "E₀" => balancedShahidiSourceTensorEquiv T ha hb A B
local notation "E₁" => balancedShahidiTargetTensorEquiv T ha hb A B
local notation "Mat" => Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier

private theorem sourceTensor_param_eq (s t : ℂ) (v : BlockTensor T D πAB) :
    E₀ s v = E₀ t v := by
  have he : (E₀ s).toLinearMap = (E₀ t).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    exact (balancedShahidiSourceTensorEquiv_tprod T ha hb A B s w).trans
      (balancedShahidiSourceTensorEquiv_tprod T ha hb A B t w).symm
  exact DFunLike.congr_fun he v

private theorem targetTensor_param_eq (s t : ℂ) (v : BlockTensor T C πBA) :
    E₁ s v = E₁ t v := by
  let e := tensorReindex («T» := T) (B := D) πAB τ
  obtain ⟨w, rfl⟩ := e.surjective v
  rw [balancedShahidiTargetTensorEquiv_reindex, balancedShahidiTargetTensorEquiv_reindex,
    sourceTensor_param_eq m n A B s t]

/-- Extend a fixed compact section to the balanced target model. -/
def balancedTargetFlatSection (v : induced T C πBA 0) (s : ℂ) :
    (T).ShahidiTargetSpace ha hb s A.representation B.representation :=
  E s (extendParameter v (balancedTarget s))

set_option maxHeartbeats 1100000 in
/-- The balanced extension preserves the compact data. -/
theorem balancedTargetFlatSection_isFlat (v : induced T C πBA 0) :
    IsFlatShahidiTargetFamily F m n A B (balancedTargetFlatSection m n A B v) := by
  intro s k
  have h (z : ℂ) :
      inducedEval (extendParameter v (balancedTarget z)) k.val = inducedEval v k.val :=
    congrFun (compactRestriction_extendParameter v (balancedTarget z)) k
  change (T).shahidiTargetEval ha hb s A.representation B.representation
      (E s (extendParameter v (balancedTarget s))) k.val =
    (T).shahidiTargetEval ha hb 0 A.representation B.representation
      (E 0 (extendParameter v (balancedTarget 0))) k.val
  rw [balancedShahidiTargetEquiv_eval, balancedShahidiTargetEquiv_eval, h s, h 0,
    targetTensor_param_eq m n A B s 0]

private theorem activeTarget_shift (s : ℂ) :
    (fun i => activeTarget s i + -(s / 2)) = balancedTarget s := by
  funext i
  fin_cases i
  · simp [permutedParameter, balancedTwoBlockParameter, adjacentSlice]
  · simp [permutedParameter, balancedTwoBlockParameter, adjacentSlice]
    ring

private theorem analyticAt_activeTarget (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => activeTarget z) s := by
  let e : ℂ →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi ![0, ContinuousLinearMap.id ℂ ℂ]
  have h : (fun z : ℂ => activeTarget z) = e := by
    funext z i
    fin_cases i <;> simp [e, adjacentSlice]
  rw [h]
  exact e.analyticAt s

private theorem swappedCell_determinantNorm (x : Mat) :
    (T).determinantNorm _ ((blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
      upper (m + 1) (n + 1) F.Carrier x) = 1 := by
  have hw := determinantNorm_eq_one_of_mem_integralSubgroup («T» := T)
    (blockWeyl (m + 1) (n + 1) F.Carrier)
    ((GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      ((Conductor.mem_integralSubgroup _ _ _).mp (OpenCell.blockWeyl_mem_integralSubgroup F m n)))
  have hu := TwoBlockDeformation.determinantNorm_eq_one_of_mem_upperUnipotent F T
    (upperToUnipotent (m + 1) (n + 1) F.Carrier (Multiplicative.ofAdd x)).property
  rw [map_mul, map_inv, hw]
  change (1 : ℝ≥0ˣ)⁻¹ * (T).determinantNorm _ (upperToUnipotent (m + 1) (n + 1)
    F.Carrier (Multiplicative.ofAdd x)).val = 1
  rw [hu, inv_one, mul_one]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2200000 in
/-- The swapped Jacquet value of a flat section is regular on the slice with
the second target block carrying the variable exponent. -/
theorem exists_regular_balancedTargetFlatJacquet
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ)
    (μ : Measure Mat) [IsFiniteMeasureOnCompacts μ]
    (J : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation →ₗ[ℂ] ℂ)
    (hst : ∀ s, (T).IsLeviTargetJacquetFunctional s A.representation B.representation ψ
      ℓA ℓB μ (J s))
    (hhol : ∀ f : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation,
      IsFlatShahidiTargetFamily F m n A B f → ∀ s, AnalyticAt ℂ (fun z => J z (f z)) s)
    (v : induced T C πBA 0) :
    ∃ b : RegularFunction T Unit, ∀ s : ℂ,
      J s (balancedTargetFlatSection m n A B v s) = regularEval T b (fun _ => s) := by
  let g (x : Mat) := (blockWeyl (m + 1) (n + 1) F.Carrier)⁻¹ *
    upper (m + 1) (n + 1) F.Carrier x
  let κ := upperJacquetKernel m n ψ
  let ℓ := (pairFunctional ℓB ℓA).comp (E₁ 0).toLinearMap
  let L s := J s (balancedTargetFlatSection m n A B v s)
  have hg : Continuous g := continuous_const.mul (continuous_upper (m + 1) (n + 1) F.Carrier)
  have hκ : IsLocallyConstant κ := by
    have h : κ = fun x : Mat => ψ.complex (-(x (Fin.last m) 0)) :=
      funext (upperJacquetKernel_eq_neg_corner m n ψ)
    rw [h]
    have hentry : Continuous (fun x : Mat => x (Fin.last m) (0 : Fin (n + 1))) :=
      (continuous_apply (0 : Fin (n + 1))).comp
        (continuous_apply (A := fun _ : Fin (m + 1) => Fin (n + 1) → F.Carrier) (Fin.last m))
    exact ((T).isLocallyConstant_additiveCharacter ψ).comp_continuous hentry.neg
  have hstable (s : ℂ) : HasActionStableIntegral
      (upperUnipotent (m + 1) F.Carrier × upperUnipotent (n + 1) F.Carrier) μ
      (fun x => κ x * ℓ (inducedEval (extendParameter v (activeTarget s)) (g x))) (L s) := by
    apply HasActionStableIntegral.congr (hst s (balancedTargetFlatSection m n A B v s))
    intro x
    change κ x * pairFunctional ℓB ℓA ((T).shahidiTargetEval ha hb s
      A.representation B.representation (E s (extendParameter v (balancedTarget s))) (g x)) =
      κ x * ℓ (inducedEval (extendParameter v (activeTarget s)) (g x))
    rw [balancedShahidiTargetEquiv_eval, targetTensor_param_eq m n A B s 0]
    have hx : (T).determinantNorm _ (g x) = 1 := swappedCell_determinantNorm (F := F) m n x
    have he : inducedEval (π := πBA) (extendParameter v (balancedTarget s)) (g x) =
        inducedEval (π := πBA) (extendParameter v (activeTarget s)) (g x) :=
      (congrArg (fun t : Fin (C).length → ℂ =>
        inducedEval (π := πBA) (extendParameter v t) (g x)) (activeTarget_shift m n s).symm).trans
        (inducedEval_extendParameter_shift_of_norm_eq_one πBA v (activeTarget s) (-(s / 2)) (g x) hx)
    rw [he]
    rfl
  obtain ⟨b, hb'⟩ := exists_truncatedFlatCoefficient_regular_of_stabilizes
    F (m + 1) (n + 1) πBA μ v g hg κ hκ ℓ activeTarget analyticAt_activeTarget L
      (hhol _ (balancedTargetFlatSection_isFlat m n A B v)) hstable
  let i : Fin (C).length := (show Fin 2 from 1)
  refine ⟨pullbackRegularParameter (adjacentSliceCoordinates T i)
    (adjacentSliceCoordinates_kernel T i) b, fun s => (hb' s).symm.trans ?_⟩
  simp only [regularEval, pullbackRegularParameter_apply, pullbackParameterCharacter_adjacentSlice]
  rfl

local notation "activeSource" => fun s : ℂ => adjacentSlice (0 : Fin 2) (fun _ => s)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2800000 in
/-- Applying the swapped Jacquet functional to the balanced transport of
the rational numerator gives a regular scalar in the active coordinate. -/
theorem exists_regular_activeIntertwinerJacquetNumerator
    (J : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation →ₗ[ℂ] ℂ)
    (hJ : ∀ v : induced T C πBA 0, ∃ b : RegularFunction T Unit, ∀ s : ℂ,
      J s (balancedTargetFlatSection m n A B v s) = regularEval T b (fun _ => s))
    (P : TwoBlockIntertwinerPresentation ha hb A B)
    (hP : ∃ t : Unit → ℂ, P.IsRegularAt (adjacentSlice (0 : Fin 2) t))
    (v : induced T D πAB 0) :
    ∃ b : RegularFunction T Unit, ∀ s : ℂ,
      J s (E s (extendParameter (P.num (activeSource s)
        (extendParameter v (activeSource s))) (balancedTarget s))) = regularEval T b (fun _ => s) := by
  let Q := P.adjacentSliceRestriction hP
  obtain ⟨k, d, w, hQ⟩ := Q.chartNumerator_polynomial (compactRestriction v)
  let i₀ := compactRestriction («T» := T) (B := C) (π := πBA) (s := 0)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i₀
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0))
  have hr' (u : induced T C πBA 0) : r (compactRestriction u) = u :=
    LinearMap.congr_fun hr u
  choose b hb' using fun i : Fin k => hJ (r (w i))
  refine ⟨∑ i, d i * b i, fun s => ?_⟩
  let t : Unit → ℂ := fun _ => s
  let f := extendParameter v (activeSource s)
  let V := P.num (activeSource s) f
  let e (z : ℂ) := extendParameterEquiv πBA 0 (balancedTarget z)
  let Lchart : CompactChart T C πBA →ₗ[ℂ] ℂ :=
    (J s).comp ((E s).toLinearMap.comp ((e s).toLinearMap.comp r))
  have hchart : Q.chartNumerator (parameterPoint T t) (compactRestriction v) =
      compactRestriction (extendParameter V 0) := by
    have h : compactRestriction V =
        Q.chartNumerator (parameterPoint T t) (compactRestriction f) := Q.chart t f
    rw [compactRestriction_extendParameter v (activeSource s)] at h
    exact h.symm.trans (compactRestriction_extendParameter V 0).symm
  have hcomp : extendParameter (extendParameter V 0) (balancedTarget s) =
      extendParameter V (balancedTarget s) := by
    apply compactRestriction_injective (balancedTarget s)
    simp only [compactRestriction_extendParameter]
  have he (i : Fin k) : Lchart (w i) = regularEval T (b i) t := hb' i s
  calc
    J s (E s (extendParameter V (balancedTarget s))) =
        Lchart (Q.chartNumerator (parameterPoint T t) (compactRestriction v)) := by
      rw [hchart]
      change J s (E s (extendParameter V (balancedTarget s))) =
        J s (E s (extendParameter (r (compactRestriction (extendParameter V 0)))
          (balancedTarget s)))
      rw [hr', hcomp]
    _ = ∑ i, regularEval T (d i) t * regularEval T (b i) t := by
      have h := hQ ⟨parameterPoint T t, Set.mem_univ _⟩
      change Q.chartNumerator (parameterPoint T t) (compactRestriction v) =
        ∑ i, regularEval T (d i) t • w i at h
      rw [h, map_sum]
      simp only [map_smul, smul_eq_mul, he]
    _ = regularEval T (∑ i, d i * b i) t := by
      simp only [← regularEvalHom_apply, map_sum, map_mul]

end Langlands.Shahidi
