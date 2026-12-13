import Langlands.Global.GeneralLinearResidualBlockSwapPairingPoleProfile
import Langlands.Global.AdelicMellinWeightedHeightInversion
import Langlands.Analysis.VerticalSegmentShiftSimplePoles

/-! # The scalar kernel on the two-block contour

After conjugating the packet pairing, its compact-height coefficients
combine into an entire weight on the two-block spectral line. Multiplying
the meromorphic pairing by this weight preserves its pole profile. The
normal form of the weighted pairing with its possible simple pole cleared
is analytic on the closed right half-plane and gives the rectangle residue.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis AdelicGroupPoints

/-- Multiply by the possible pole equation and take meromorphic normal form. -/
def rightHalfPlanePoleNumerator (M : ℂ → ℂ) : ℂ → ℂ :=
  toMeromorphicNFOn (fun z => (z - 1) * M z) Set.univ

private theorem meromorphic_sub_one : Meromorphic (fun z : ℂ => z - 1) :=
  fun _ => (analyticAt_id.sub analyticAt_const).meromorphicAt

theorem HasRightHalfPlanePoleProfile.analyticAt_numerator {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M)
    {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ (rightHalfPlanePoleNumerator M) z := by
  apply analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg
    (meromorphic_sub_one.fun_mul hM)
  rw [fun_meromorphicOrderAt_mul (meromorphic_sub_one z) (hM z)]
  by_cases he : z = 1
  · subst z
    rw [meromorphicOrderAt_id_sub_const]
    calc
      0 = (1 : WithTop ℤ) + (-1) := by norm_num
      _ ≤ _ := add_le_add_right hp.2.1 _
  · exact add_nonneg (analyticAt_id.sub analyticAt_const).meromorphicOrderAt_nonneg
      (hp.1 z hz he)

theorem HasRightHalfPlanePoleProfile.hasResidueAt_numerator {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M) :
    HasResidueAt M 1 (rightHalfPlanePoleNumerator M 1) := by
  have hg : Tendsto (rightHalfPlanePoleNumerator M) (𝓝[≠] (1 : ℂ))
      (𝓝 (rightHalfPlanePoleNumerator M 1)) :=
    (hp.analyticAt_numerator hM (z := 1) (by simp)).continuousAt.continuousWithinAt
  exact hg.congr' ((meromorphic_sub_one.fun_mul hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
    (mem_univ (1 : ℂ)))

private theorem numerator_eq_mul_of_nonneg {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M) {z : ℂ}
    (hz : 0 ≤ z.re) (hord : 0 ≤ meromorphicOrderAt M z) :
    rightHalfPlanePoleNumerator M z = (z - 1) * toMeromorphicNFOn M Set.univ z := by
  have h₁ : Tendsto (rightHalfPlanePoleNumerator M) (𝓝[≠] z)
      (𝓝 (rightHalfPlanePoleNumerator M z)) :=
    (hp.analyticAt_numerator hM hz).continuousAt.continuousWithinAt
  have h₂ : Tendsto (fun s => (s - 1) * toMeromorphicNFOn M Set.univ s)
      (𝓝[≠] z) (𝓝 ((z - 1) * toMeromorphicNFOn M Set.univ z)) :=
    ((analyticAt_id.sub analyticAt_const).fun_mul
      (analyticAt_toMeromorphicNFOn_of_meromorphicOrderAt_nonneg hM hord)).continuousAt.continuousWithinAt
  have he : rightHalfPlanePoleNumerator M =ᶠ[𝓝[≠] z]
      fun s => (s - 1) * toMeromorphicNFOn M Set.univ s :=
    ((meromorphic_sub_one.fun_mul hM).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE
      (mem_univ z)).trans (Filter.EventuallyEq.rfl.mul
        (hM.meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)).symm)
  exact tendsto_nhds_unique (h₁.congr' he) h₂

/-- The residue vanishes when the pole condition fails. -/
theorem HasRightHalfPlanePoleProfile.numerator_one_eq_zero {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M) (hc : ¬ cond) :
    rightHalfPlanePoleNumerator M 1 = 0 := by
  have hord : 0 ≤ meromorphicOrderAt M 1 := le_of_not_gt (fun h => hc (hp.2.2 h))
  rw [numerator_eq_mul_of_nonneg hp hM (by simp) hord, sub_self, zero_mul]

/-- On the boundary of a contour avoiding `1`, division of the cleared
numerator gives the meromorphic normal form of the pairing. -/
theorem HasRightHalfPlanePoleProfile.numerator_div_sub_one {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M) {z : ℂ}
    (hz : 0 ≤ z.re) (hne : z ≠ 1) :
    rightHalfPlanePoleNumerator M z / (z - 1) = toMeromorphicNFOn M Set.univ z := by
  rw [numerator_eq_mul_of_nonneg hp hM hz (hp.1 z hz hne), mul_comm, mul_div_cancel_right₀ _
    (sub_ne_zero.mpr hne)]

set_option maxHeartbeats 600000 in
/-- The finite contour shift for a meromorphic pairing with the right half-plane
pole profile. The residue term is the value of the cleared numerator at `1`. -/
theorem HasRightHalfPlanePoleProfile.verticalSegmentIntegral_shift {M : ℂ → ℂ} {cond : Prop}
    (hp : HasRightHalfPlanePoleProfile M cond) (hM : Meromorphic M)
    {b a lo hi : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (h₁a : 1 < a) (hlo : lo < 0) (hhi : 0 < hi) :
    let f := toMeromorphicNFOn M Set.univ
    I * verticalSegmentIntegral f a lo hi - I * verticalSegmentIntegral f b lo hi =
      (2 * Real.pi : ℂ) * I * rightHalfPlanePoleNumerator M 1 +
        (horizontalSegmentIntegral f b a hi - horizontalSegmentIntegral f b a lo) := by
  classical
  let g := rightHalfPlanePoleNumerator M
  let f := toMeromorphicNFOn M Set.univ
  let q := fun z : ℂ => g z / (z - 1)
  change I * verticalSegmentIntegral f a lo hi - I * verticalSegmentIntegral f b lo hi = _
  have hba := hb₁.le.trans h₁a.le
  have hlohi := hlo.le.trans hhi.le
  have hD : DifferentiableOn ℂ g (Icc b a ×ℂ Icc lo hi) := by
    intro z hz
    exact (hp.analyticAt_numerator hM (hb.trans hz.1.1)).differentiableAt.differentiableWithinAt
  have hShift := verticalSegmentIntegral_sub_eq_residues ({1} : Finset ℂ) g hba hlohi
    (by simpa using And.intro hb₁ h₁a)
    (by simpa using And.intro hlo.ne' hhi.ne) hD
  have hFilter : ({1} : Finset ℂ).filter (fun z => lo < z.im ∧ z.im < hi) = {1} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨And.left, fun hz => ⟨hz, hz ▸ by simpa using And.intro hlo hhi⟩⟩
  have hShift' :
      I * verticalSegmentIntegral q a lo hi - I * verticalSegmentIntegral q b lo hi =
        (2 * Real.pi : ℂ) * I * g 1 +
          (horizontalSegmentIntegral q b a hi - horizontalSegmentIntegral q b a lo) := by
    rw [hFilter] at hShift
    simpa [q, simplePoleCoefficient] using hShift
  have hVert (c : ℝ) (hc : 0 ≤ c) (hn : c ≠ 1) :
      verticalSegmentIntegral q c lo hi = verticalSegmentIntegral f c lo hi := by
    apply intervalIntegral.integral_congr
    intro x _
    apply hp.numerator_div_sub_one hM
    · simpa using hc
    · intro he
      apply hn
      simpa using congrArg Complex.re he
  have hHoriz (c : ℝ) (hn : c ≠ 0) :
      horizontalSegmentIntegral q b a c = horizontalSegmentIntegral f b a c := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxb : b ≤ x := (uIcc_of_le hba ▸ hx).1
    apply hp.numerator_div_sub_one hM
    · simpa using hb.trans hxb
    · intro he
      apply hn
      simpa using congrArg Complex.im he
  rwa [hVert a (hb.trans hba) h₁a.ne', hVert b hb hb₁.ne,
    hHoriz hi hhi.ne', hHoriz lo hlo.ne] at hShift'

section HeightWeight

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem compactHeightLaplace_conj {n : ℕ} (f : V[n] → ℂ) (z : Fin n → ℂ) :
    conj (compactHeightLaplace f z) =
      compactHeightLaplace (fun x => conj (f x)) (fun j => conj (z j)) := by
  change conj (∫ x : V[n], Complex.exp (-∑ j, z j * (x j : ℂ)) * f x) =
    ∫ x : V[n], Complex.exp (-∑ j, conj (z j) * (x j : ℂ)) * conj (f x)
  rw [← integral_conj]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, ← Complex.exp_conj, map_neg, map_sum, Complex.conj_ofReal]

/-- The product of the source and conjugated target compact-height
coefficients as a function of one complex spectral variable. -/
def blockSwapContourWeight {n : ℕ} (source : V[1] → ℂ) (target : V[n] → ℂ)
    (direction : Fin n → ℂ) (z : ℂ) : ℂ :=
  compactHeightLaplace source (fun _ => z) *
    compactHeightLaplace (fun x => conj (target x)) (fun j => -(z * direction j))

theorem differentiable_blockSwapContourWeight {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ}
    (hsc : Continuous source) (hss : HasCompactSupport source)
    (htc : Continuous target) (hts : HasCompactSupport target) (direction : Fin n → ℂ) :
    Differentiable ℂ (blockSwapContourWeight source target direction) := by
  have he : Function.support (fun x => conj (target x)) = Function.support target := by
    ext x
    simp [Function.mem_support]
  have hts' : HasCompactSupport (fun x => conj (target x)) := by
    change IsCompact (closure (Function.support (fun x => conj (target x))))
    rw [he]
    exact hts
  exact ((differentiable_compactHeightLaplace hsc hss).comp
    (differentiable_pi.mpr fun _ => differentiable_id)).mul
    ((differentiable_compactHeightLaplace (Complex.continuous_conj.comp htc) hts').comp
      (differentiable_pi.mpr fun j => (differentiable_id.mul_const (direction j)).neg))

/-- The entire weight gives the conjugate of the two compact-height
coefficients in the Gram integrand on the contour. -/
theorem blockSwapContourWeight_eq_conj_coefficients {n : ℕ}
    (source : V[1] → ℂ) (target : V[n] → ℂ) (direction : Fin n → ℂ) (σ x : Fin 1 → ℝ) :
    let z := (σ 0 : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * I
    blockSwapContourWeight source target direction z =
      conj (conj (compactHeightSpectralCoefficient source σ x) *
        compactHeightLaplace target (fun j => -conj (z * direction j))) := by
  intro z
  rw [map_mul, Complex.conj_conj, compactHeightLaplace_conj]
  unfold blockSwapContourWeight compactHeightSpectralCoefficient
  congr 1
  congr 1
  funext j
  simp only [map_neg, Complex.conj_conj]

theorem HasContinuationWithPoleProfile.mul_blockSwapContourWeight
    {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ} {f : ℂ → ℂ} {cond : Prop}
    (h : HasContinuationWithPoleProfile f cond)
    (hsc : Continuous source) (hss : HasCompactSupport source)
    (htc : Continuous target) (hts : HasCompactSupport target) (direction : Fin n → ℂ) :
    HasContinuationWithPoleProfile (blockSwapContourWeight source target direction * f) cond :=
  h.analytic_mul (differentiable_blockSwapContourWeight hsc hss htc hts direction).analyticAt

end HeightWeight

end Langlands.Global.CuspidalPairEisenstein
