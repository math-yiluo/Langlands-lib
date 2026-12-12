import Mathlib.Algebra.BigOperators.Fin
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Convolution
import Langlands.Representation.RealReductive.ConstantTermContinuityReductionStatement
import Langlands.Representation.RealReductive.ConstantTermSliceDerivatives

/-! # Reduction of the constant-term continuity theorem

The nilradical estimate controls the mixed seminorms of the normalized
constant term. The split derivative formula and the seminorm bounds for
conjugation averaging then give the uniform estimate in the split variable. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

open RealReductiveGroup
open private zeroGroupExp_zero from
  Langlands.Representation.RealReductive.ConstantTermSliceDerivatives
open private schwartzDerivativeSeminorm_add_le schwartzDerivativeSeminorm_smul from
  Langlands.Representation.RealReductive.Schwartz

variable (P : ParabolicPair R)

private def splitHeight (Y : P.splitZeroPart) : ℝ :=
  1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G)

private theorem splitHeight_pos (Y : P.splitZeroPart) : 0 < P.splitHeight Y :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (R.cartanLength_nonneg _))

private theorem coe_leviSlicePoint (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) :
    (P.leviSlicePoint m Y : G) =
      ((m : P.leviSubgroup) : G) * ((P.splitZeroExp Y : R.zeroGroup) : G) :=
  rfl

variable (d : R.IwasawaCoordinates) (dL : P.leviGroup.IwasawaCoordinates)
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]

private theorem exists_sphericalDecayWeight_integral_le
    (hXi : ConstantTermXiEstimateStatement.{u, v}) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (s : ℝ) (C : ℝ≥0), 0 ≤ s ∧ ∀ (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart),
      Integrable (fun n : P.nilradicalSubgroup =>
        sphericalDecayWeight d s ((n : G) * (P.leviSlicePoint m Y : G))) μN ∧
      Real.exp (-P.splitZeroRho Y) *
        (∫ n : P.nilradicalSubgroup, sphericalDecayWeight d s ((n : G) * (P.leviSlicePoint m Y : G))
          ∂μN) ≤ (C : ℝ) * sphericalDecayWeight dL r (m : P.leviSubgroup) * P.splitHeight Y ^ (-r) := by
  obtain ⟨s₀, C₀, h₀⟩ := hXi 𝔸 G R P d dL μN r hr
  let s := max s₀ 0
  refine ⟨s, Real.toNNReal C₀, le_max_right _ _, fun m Y => ?_⟩
  let x := (P.leviSlicePoint m Y : G)
  have hOriginal :
      Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s₀ ((n : G) * x)) μN ∧
        Real.exp (-P.splitZeroRho Y) *
          (∫ n : P.nilradicalSubgroup, sphericalDecayWeight d s₀ ((n : G) * x) ∂μN) ≤
          C₀ * sphericalDecayWeight dL r (m : P.leviSubgroup) * P.splitHeight Y ^ (-r) := by
    simpa only [sphericalDecayWeight, x, coe_leviSlicePoint, splitZeroRho, LinearMap.comp_apply,
      Submodule.coe_subtype, splitHeight, mul_assoc] using h₀ m Y
  have hw (n : P.nilradicalSubgroup) :
      sphericalDecayWeight d s ((n : G) * x) ≤ sphericalDecayWeight d s₀ ((n : G) * x) :=
    sphericalDecayWeight_antitone d _ (le_max_left _ _)
  have hI : Integrable (fun n : P.nilradicalSubgroup =>
      sphericalDecayWeight d s ((n : G) * x)) μN := by
    refine hOriginal.1.mono' (((continuous_sphericalDecayWeight d s).comp
      (continuous_subtype_val.mul_const x)).aestronglyMeasurable) (ae_of_all _ fun n => ?_)
    rw [Real.norm_of_nonneg (sphericalDecayWeight_nonneg d s _)]
    exact hw n
  refine ⟨hI, ?_⟩
  calc
    _ ≤ Real.exp (-P.splitZeroRho Y) *
        (∫ n : P.nilradicalSubgroup, sphericalDecayWeight d s₀ ((n : G) * x) ∂μN) :=
      mul_le_mul_of_nonneg_left (integral_mono hI hOriginal.1 hw) (Real.exp_nonneg _)
    _ ≤ C₀ * sphericalDecayWeight dL r (m : P.leviSubgroup) * P.splitHeight Y ^ (-r) :=
      hOriginal.2
    _ ≤ (Real.toNNReal C₀ : ℝ) * sphericalDecayWeight dL r (m : P.leviSubgroup) *
        P.splitHeight Y ^ (-r) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (sphericalDecayWeight_nonneg dL r _))
        (Real.rpow_nonneg (P.splitHeight_pos Y).le _)

include dL in
private theorem exists_integrable_sphericalDecayWeight_nilradical
    (hXi : ConstantTermXiEstimateStatement.{u, v}) :
    ∃ s : ℝ, 0 ≤ s ∧ Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s (n : G)) μN := by
  obtain ⟨s, _, hs, h⟩ := P.exists_sphericalDecayWeight_integral_le d dL μN hXi 0 le_rfl
  have hz : (P.splitZeroExp 0 : R.zeroGroup) = 1 := by
    rw [← P.zeroGroupExp_splitZeroLieInclusion, map_zero, zeroGroupExp_zero]
  have h₁ : (P.leviSlicePoint 1 0 : G) = 1 := by
    rw [leviSlicePoint, map_one, hz, mul_one]
    rfl
  exact ⟨s, hs, by simpa only [h₁, mul_one] using (h 1 0).1⟩

private theorem exists_constantTermSlice_seminorm_le
    (hXi : ConstantTermXiEstimateStatement.{u, v}) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hN : Integrable (fun n : P.nilradicalSubgroup => sphericalDecayWeight d s₀ (n : G)) μN)
    (left right : List P.leviGroup.zeroGroupLieAlgebra) (r : ℝ) (hr : 0 ≤ r) :
    ∃ (s : ℝ) (C : ℝ≥0), 0 ≤ s ∧ ∀ (F : R.zeroGroup → ℂ), schwartzSpace d F →
      ∀ Y : P.splitZeroPart,
        ENNReal.ofReal (P.splitHeight Y ^ r) *
          schwartzDerivativeSeminorm dL left right r (P.constantTermSlice μN F Y) ≤
          (C : ℝ≥0∞) * schwartzDerivativeSeminorm d (left.map P.leviZeroLieInclusion)
            (right.map P.leviZeroLieInclusion) s F := by
  obtain ⟨s, C, hs, hBound⟩ := P.exists_sphericalDecayWeight_integral_le d dL μN hXi r hr
  refine ⟨s, C, hs, fun F hF Y => ?_⟩
  let left' := left.map P.leviZeroLieInclusion
  let right' := right.map P.leviZeroLieInclusion
  let p := schwartzDerivativeSeminorm d left' right' s F
  have hp : p ≠ ⊤ := (hF.2 left' right' s hs).ne
  let D := R.mixedInvariantDerivative left' right' F
  rw [schwartzDerivativeSeminorm, P.mixedInvariantDerivative_constantTermSlice μN d hs₀ hN hF,
    HarishChandraSchwartz.nu, ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  let x := P.leviSlicePoint m Y
  let W := sphericalDecayWeight dL r (m : P.leviSubgroup)
  let A := P.splitHeight Y
  obtain ⟨hI, hInt⟩ := hBound m Y
  have hDom : ‖P.nilradicalIntegral μN D x‖ ≤
      ∫ n : P.nilradicalSubgroup, p.toReal * sphericalDecayWeight d s ((n : G) * (x : G)) ∂μN := by
    apply norm_integral_le_of_norm_le (hI.const_mul p.toReal)
    exact ae_of_all _ fun n =>
      norm_le_schwartzDerivativeSeminorm d left' right' hp
        (Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup n * x)
  have hNorm : ‖P.constantTermSlice μN D Y m‖ ≤ (C : ℝ) * p.toReal * (W * A ^ (-r)) := by
    rw [constantTermSlice_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (-P.splitZeroRho Y) *
          (∫ n : P.nilradicalSubgroup, p.toReal * sphericalDecayWeight d s ((n : G) * (x : G)) ∂μN) :=
        mul_le_mul_of_nonneg_left hDom (Real.exp_nonneg _)
      _ = p.toReal * (Real.exp (-P.splitZeroRho Y) *
          ∫ n : P.nilradicalSubgroup, sphericalDecayWeight d s ((n : G) * (x : G)) ∂μN) := by
        rw [integral_const_mul]
        ring
      _ ≤ p.toReal * ((C : ℝ) * W * A ^ (-r)) := mul_le_mul_of_nonneg_left hInt ENNReal.toReal_nonneg
      _ = _ := by ring
  have hEnorm : ‖P.constantTermSlice μN D Y m‖ₑ ≤
      (C : ℝ≥0∞) * p * (ENNReal.ofReal W * ENNReal.ofReal (A ^ (-r))) := by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hNorm).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hp,
      ENNReal.ofReal_mul (sphericalDecayWeight_nonneg dL r _)]
  let wL := HarishChandraSchwartz.weight (fun m : P.leviGroup.zeroGroup => sphericalXi dL (m : P.leviSubgroup))
    (fun m : P.leviGroup.zeroGroup => P.leviGroup.cartanLength (m : P.leviSubgroup)) r m
  have hLevi : wL * ENNReal.ofReal W = 1 :=
    HarishChandraSchwartz.weight_mul_ofReal (fun m => sphericalXi_pos dL (m : P.leviSubgroup))
      (fun m => P.leviGroup.cartanLength_nonneg (m : P.leviSubgroup)) r m
  have hSplit : ENNReal.ofReal (A ^ r) * ENNReal.ofReal (A ^ (-r)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (P.splitHeight_pos Y).le _),
      ← Real.rpow_add (P.splitHeight_pos Y), add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  change ENNReal.ofReal (A ^ r) * (‖P.constantTermSlice μN D Y m‖ₑ * wL) ≤ (C : ℝ≥0∞) * p
  calc
    _ ≤ ENNReal.ofReal (A ^ r) *
        (((C : ℝ≥0∞) * p * (ENNReal.ofReal W * ENNReal.ofReal (A ^ (-r)))) * wL) := by
      gcongr
    _ = (C : ℝ≥0∞) * p *
        ((wL * ENNReal.ofReal W) * (ENNReal.ofReal (A ^ r) * ENNReal.ofReal (A ^ (-r)))) := by ring
    _ = _ := by rw [hLevi, hSplit, mul_one, mul_one]

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem schwartzDerivativeSeminorm_splitConstantTermDerivative_le
    {F : R.zeroGroup → ℂ} (hF : schwartzSpace d F) (V : P.splitZeroPart)
    (left right : List R.zeroGroupLieAlgebra) (s : ℝ) :
    schwartzDerivativeSeminorm d left right s (P.splitConstantTermDerivative V F) ≤
      schwartzDerivativeSeminorm d left (right ++ [P.splitZeroLieInclusion V]) s F +
        ‖(P.splitZeroRho V : ℂ)‖ₑ * schwartzDerivativeSeminorm d left right s F := by
  have hR := schwartzSpace_rightInvariantDerivative d hF (P.splitZeroLieInclusion V)
  have hρ : schwartzSpace d ((P.splitZeroRho V : ℂ) • F) :=
    (schwartzSubmodule d).smul_mem _ hF
  rw [splitConstantTermDerivative]
  refine (schwartzDerivativeSeminorm_add_le d left right s hR.1 hρ.1).trans_eq ?_
  rw [schwartzDerivativeSeminorm_smul d left right s _ hF.1]
  unfold schwartzDerivativeSeminorm
  rw [mixedInvariantDerivative_rightInvariantDerivative]

omit [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] in
private theorem exists_foldr_splitConstantTermDerivative_average_seminorm_le
    (hK : ConjugationAverageSchwartzStatement.{u, v}) (w : List P.splitZeroPart)
    (left right : List R.zeroGroupLieAlgebra) (s : ℝ) (hs : 0 ≤ s) :
    ∃ (C : ℝ≥0) (n : ℕ) (left' right' : Fin n → List R.zeroGroupLieAlgebra) (t : Fin n → ℝ),
      ∀ (f : R.zeroGroup → ℂ), schwartzSpace d f →
        schwartzDerivativeSeminorm d left right s
          (w.foldr P.splitConstantTermDerivative (R.conjugationAverage f)) ≤
          (C : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (t i) f := by
  induction w generalizing right with
  | nil => exact (hK 𝔸 G R d).2 left right s hs
  | cons V w ih =>
    obtain ⟨C₁, n₁, l₁, r₁, t₁, h₁⟩ := ih (right ++ [P.splitZeroLieInclusion V])
    obtain ⟨C₂, n₂, l₂, r₂, t₂, h₂⟩ := ih right
    let c := ‖(P.splitZeroRho V : ℂ)‖₊
    let C := C₁ ⊔ c * C₂
    refine ⟨C, n₁ + n₂, Fin.append l₁ l₂, Fin.append r₁ r₂, Fin.append t₁ t₂, fun f hf => ?_⟩
    let F := w.foldr P.splitConstantTermDerivative (R.conjugationAverage f)
    have hF := P.schwartzSpace_foldr_splitConstantTermDerivative d ((hK 𝔸 G R d).1 f hf) w
    let S₁ := ∑ i : Fin n₁, schwartzDerivativeSeminorm d (l₁ i) (r₁ i) (t₁ i) f
    let S₂ := ∑ i : Fin n₂, schwartzDerivativeSeminorm d (l₂ i) (r₂ i) (t₂ i) f
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    change schwartzDerivativeSeminorm d left right s (P.splitConstantTermDerivative V F) ≤
      (C : ℝ≥0∞) * (S₁ + S₂)
    calc
      _ ≤ schwartzDerivativeSeminorm d left (right ++ [P.splitZeroLieInclusion V]) s F +
          (c : ℝ≥0∞) * schwartzDerivativeSeminorm d left right s F :=
        P.schwartzDerivativeSeminorm_splitConstantTermDerivative_le d hF V left right s
      _ ≤ (C₁ : ℝ≥0∞) * S₁ + (c : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * S₂) := by
        have h₁' := h₁ f hf
        have h₂' := h₂ f hf
        gcongr
      _ = (C₁ : ℝ≥0∞) * S₁ + ((c * C₂ : ℝ≥0) : ℝ≥0∞) * S₂ := by
        rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ (C : ℝ≥0∞) * (S₁ + S₂) := by
        have hC₁ : (C₁ : ℝ≥0∞) ≤ (C : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_sup_left
        have hC₂ : ((c * C₂ : ℝ≥0) : ℝ≥0∞) ≤ (C : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_sup_right
        rw [mul_add]
        gcongr

end ParabolicPair

open RealReductiveGroup ParabolicPair

theorem constantTermContinuityReduction : ConstantTermContinuityReductionStatement.{u, v} := by
  intro hK hXi 𝔸 _ _ _ _ _ G _ _ _ R P d dL _ _ μN _
  let : NormedSpace ℝ P.splitZeroPart := Submodule.normedSpace P.splitZeroPart
  obtain ⟨s₀, hs₀, hN⟩ := P.exists_integrable_sphericalDecayWeight_nilradical d dL μN hXi
  have hAverage := (hK 𝔸 G R d).1
  have hIterated {f : R.zeroGroup → ℂ} (hf : schwartzSpace d f)
      (k : ℕ) (w : Fin k → P.splitZeroPart) (Y : P.splitZeroPart) :
      (fun m : P.leviGroup.zeroGroup => iteratedFDeriv ℝ k (fun y : P.splitZeroPart =>
        P.constantTerm μN (R.conjugationAverage f) (P.leviZeroToSlice m * P.splitZeroExp y)) Y w) =
        P.constantTermSlice μN ((List.ofFn w).foldr P.splitConstantTermDerivative
          (R.conjugationAverage f)) Y :=
    funext fun m => P.iteratedFDeriv_constantTermSlice_split μN d hs₀ hN (hAverage f hf) m k w Y
  refine ⟨?_, ?_, ?_⟩
  · intro f hf m Y
    exact (P.contDiff_constantTermSlice μN d hs₀ hN (hAverage f hf) m).contDiffAt
  · intro f hf k w Y
    rw [hIterated hf k w Y]
    let F := (List.ofFn w).foldr P.splitConstantTermDerivative (R.conjugationAverage f)
    have hF := P.schwartzSpace_foldr_splitConstantTermDerivative d (hAverage f hf) (List.ofFn w)
    refine ⟨P.isSmoothOnZeroGroup_constantTermSlice μN d hs₀ hN hF Y, fun left right r hr => ?_⟩
    obtain ⟨s, C, hs, hBound⟩ := P.exists_constantTermSlice_seminorm_le d dL μN hXi hs₀ hN
      left right r hr
    have hFinite := (hBound F hF Y).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hF.2 _ _ s hs))
    exact ENNReal.lt_top_of_mul_ne_top_right hFinite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos (P.splitHeight_pos Y) r))
  · intro k w left right r hr
    obtain ⟨s, C₀, hs, hBound⟩ := P.exists_constantTermSlice_seminorm_le d dL μN hXi hs₀ hN
      left right r hr
    obtain ⟨C₁, n, left', right', t, hFold⟩ := P.exists_foldr_splitConstantTermDerivative_average_seminorm_le
      d hK (List.ofFn w) (left.map P.leviZeroLieInclusion) (right.map P.leviZeroLieInclusion) s hs
    refine ⟨C₀ * C₁, n, left', right', t, fun f hf Y => ?_⟩
    rw [hIterated hf k w Y]
    let F := (List.ofFn w).foldr P.splitConstantTermDerivative (R.conjugationAverage f)
    have hF := P.schwartzSpace_foldr_splitConstantTermDerivative d (hAverage f hf) (List.ofFn w)
    calc
      _ ≤ (C₀ : ℝ≥0∞) *
          schwartzDerivativeSeminorm d (left.map P.leviZeroLieInclusion)
            (right.map P.leviZeroLieInclusion) s F := hBound F hF Y
      _ ≤ (C₀ : ℝ≥0∞) * ((C₁ : ℝ≥0∞) * ∑ i, schwartzDerivativeSeminorm d (left' i) (right' i) (t i) f) := by
        have h := hFold f hf
        gcongr
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc]

end Langlands.RealReductive
