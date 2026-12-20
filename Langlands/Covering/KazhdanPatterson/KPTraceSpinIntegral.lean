import Langlands.Covering.KazhdanPatterson.KPTraceSpinTriangular

/-! # Triangular comparison for real spin coefficients in every dimension -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix MeasureTheory Finset GeneralLinear
open Langlands.QuadraticForm.CliffordSpinLift (unit)
attribute [local instance] starRingOfComm

variable {k : ℕ}
local notation:max "V" n:max => (Fin n → ℝ)
local notation:max "C₀" n:max => (UpperEntryPair n → ℝ)
local notation:max "Q" n:max => (realSpinForm n)
local notation:max "A" n:max => (CliffordAlgebra (Q n))

/-- Integrate the top row, retaining all the smaller triangular coordinates. -/
def realRowAverage (F : C₀ (k+1) → ℂ) (y : C₀ k) : ℂ :=
  ∫ v : V k, F (realMergeRow k (y,v))

variable {F : (UpperEntryPair (k+1) → ℝ) → ℂ}

theorem integral_realRowAverage (hi : Integrable F) :
    (∫ y, realRowAverage F y) = ∫ z, F z := by
  have hm := measurePreserving_realMergeRow k
  have h : Integrable (F ∘ realMergeRow k) (volume.prod volume) :=
    hm.integrable_comp_of_integrable hi
  exact (integral_prod _ h).symm.trans (hm.integral_comp' F)

theorem integrable_realRowAverage (hi : Integrable F) : Integrable (realRowAverage F) := by
  have h : Integrable (F ∘ realMergeRow k) (volume.prod volume) :=
    (measurePreserving_realMergeRow k).integrable_comp_of_integrable hi
  exact h.integral_prod_left

theorem measurable_realRowAverage (hF : Measurable F) : Measurable (realRowAverage F) := by
  have h := hF.comp (realMergeRow k).measurable
  exact (StronglyMeasurable.integral_prod_right
    (f := fun z v => F (realMergeRow k (z,v))) h.stronglyMeasurable).measurable

private theorem support_row (z : C₀ k) (v : V k) (h : F (realMergeRow k (z,v)) ≠ 0) :
    (z,v) ∈ (realMergeRow k).symm '' tsupport F :=
  ⟨_, subset_tsupport F h, (realMergeRow k).symm_apply_apply _⟩

theorem hasCompactSupport_realRowAverage (hF : HasCompactSupport F) :
    HasCompactSupport (realRowAverage F) := by
  apply HasCompactSupport.intro ((hF.isCompact.image (continuous_realMergeRow_symm k)).image
    continuous_fst)
  intro z hz
  have he (v : V k) : F (realMergeRow k (z,v)) = 0 := by
    by_contra h
    exact hz ⟨(z,v), support_row z v h, rfl⟩
  simp [realRowAverage, he]

private theorem hasCompactSupport_row (hF : HasCompactSupport F) (z : C₀ k) :
    HasCompactSupport (fun v => F (realMergeRow k (z,v))) := by
  apply HasCompactSupport.intro ((hF.isCompact.image (continuous_realMergeRow_symm k)).image
    continuous_snd)
  intro v hv
  by_contra h
  exact hv ⟨(z,v), support_row z v h, rfl⟩

theorem continuous_realRowAverage (hF : Continuous F) (hc : HasCompactSupport F) :
    Continuous (realRowAverage F) := by
  let K := Prod.snd '' ((realMergeRow k).symm '' tsupport F)
  have hK : IsCompact K := (hc.isCompact.image (continuous_realMergeRow_symm k)).image continuous_snd
  have he : realRowAverage F = fun z => ∫ v in K, F (realMergeRow k (z,v)) := by
    funext z
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => ?_)).symm
    by_contra h
    exact hv ⟨(z,v), support_row z v h, rfl⟩
  rw [he]
  exact continuous_parametric_integral_of_continuous
    (f := fun z v => F (realMergeRow k (z,v))) (hF.comp (continuous_realMergeRow k)) hK

/-- Matching on corresponding simple singular spectra suffices for the
comparison of the full real triangular integrals. -/
theorem integral_spinTriangular_weighted {a : V k} (ha : ∀ i, 0 < a i)
    {s : C₀ k → RealCliffordSpin k} (hs : IsSpinTriangular (a ^ 2) s)
    {F J : C₀ k → ℂ} (hF : Measurable F) (hi : Integrable F)
    (hJ : Continuous J) (hc : HasCompactSupport J) (p : A k →ₗ[ℝ] ℂ)
    (hFJ : ∀ y z : C₀ k, ∀ u : V k, StrictMono (u ^ 2) → ∀ L R L' R',
      RealSingularFrames (realTriangularMatrix a y) u L R →
      RealSingularFrames (realTriangularMatrix (a ^ 2) z) (u ^ 2) L' R' →
      p (unit (Q k) (s z)) * F y = Real.sqrt (triangularWeight 2 (u ^ 2)) • J z) :
    p 1 * (∫ y, F y) = ∫ z, J z := by
  induction k with
  | zero =>
    let : IsEmpty (UpperEntryPair 0) := ⟨fun ij => Fin.elim0 ij.val.1⟩
    have h (T : Matrix (Fin 0) (Fin 0) ℝ) (x : V 0) : RealSingularFrames T x 1 1 :=
      ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _, Subsingleton.elim _ _,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have he := hFJ 0 0 0 (fun i => Fin.elim0 i) _ _ _ _ (h _ _) (h _ _)
    rw [Measure.volume_pi_eq_dirac (0 : C₀ 0), integral_dirac, integral_dirac]
    simpa [hs.zero, triangularWeight, powerWeight] using he
  | succ k ih =>
    have ha' : ∀ i, 0 < (a ^ 2) i := fun i => sq_pos_of_pos (ha i)
    obtain ⟨s', hs'⟩ := exists_spinTriangular (a := Fin.tail (a ^ 2)) (fun i => ha' i.succ)
    let q := p.comp (CliffordAlgebra.map (realSpinCons k)).toLinearMap
    have hq : q 1 = p 1 := by simp [q]
    rw [← integral_realRowAverage hi, ← integral_realRowAverage (hJ.integrable_of_hasCompactSupport hc),
      ← hq]
    refine ih (a := Fin.tail a) (fun i => ha i.succ) hs' (measurable_realRowAverage hF)
      (integrable_realRowAverage hi) (continuous_realRowAverage hJ hc)
      (hasCompactSupport_realRowAverage hc) q ?_
    intro y z d hd U W L R hT hS
    have hmc (b : C₀ k) : Continuous (fun v => realMergeRow k (b,v)) :=
      (continuous_realMergeRow k).comp (continuous_const.prodMk continuous_id)
    have hd' : Function.Injective d := by
      intro i j hij
      exact hd.injective (by simp [hij])
    have hq' : q (unit (Q k) (s' z)) = p (unit (Q (k+1)) (s (realMergeRow k (z,0)))) := by
      rw [hs.zero_row ha' hs', realSpinBlock_unit]
      rfl
    rw [hq']
    refine integral_spinRow_weighted (k := k) (F := fun v => F (realMergeRow k (y,v)))
      (J := fun w => J (realMergeRow k (z,w))) hd' (ha 0) hT hS (hs.row z)
      (hF.comp (hmc y).measurable) (hJ.comp (hmc z)).measurable
      ((hJ.comp (hmc z)).integrable_of_hasCompactSupport (hasCompactSupport_row hc z)) p ?_
    intro v w u hu P D P' D' h₁ h₂
    refine hFJ (realMergeRow k (y,v)) (realMergeRow k (z,w)) u hu P D P' D' ?_ ?_
    · rw [realTriangularMatrix_mergeRow]; exact h₁
    · rw [realTriangularMatrix_mergeRow]; exact h₂

/-- In particular, the spin trace has scalar value one at the diagonal. -/
theorem integral_spinTriangular {a : V k} (ha : ∀ i, 0 < a i)
    {s : C₀ k → RealCliffordSpin k} (hs : IsSpinTriangular (a ^ 2) s)
    {F J : C₀ k → ℂ} (hF : Measurable F) (hi : Integrable F)
    (hJ : Continuous J) (hc : HasCompactSupport J)
    (hFJ : ∀ y z : C₀ k, ∀ u : V k, StrictMono (u ^ 2) → ∀ L R L' R',
      RealSingularFrames (realTriangularMatrix a y) u L R →
      RealSingularFrames (realTriangularMatrix (a ^ 2) z) (u ^ 2) L' R' →
      realSpinTrace k (s z) • F y = Real.sqrt (triangularWeight 2 (u ^ 2)) • J z) :
    (∫ y, F y) = ∫ z, J z := by
  let p := Complex.ofRealCLM.toLinearMap.comp (realCliffordScalar k)
  have hp : p 1 = 1 := by simp [p]
  have he := integral_spinTriangular_weighted ha hs hF hi hJ hc p
  rw [hp, one_mul] at he
  apply he
  intro y z u hu L R L' R' h₁ h₂
  rw [← hFJ y z u hu L R L' R' h₁ h₂, Complex.real_smul]
  rfl

end Langlands.KazhdanPatterson.KPArchRadial
