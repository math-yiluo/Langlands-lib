import Langlands.Representation.RealReductive.UnitaryBlockSingleFactorIntegral
import Langlands.Representation.RealReductive.UnitaryLieCompactDescent
import Langlands.Representation.RealReductive.UnitaryLieWallVandermonde
import Langlands.Representation.RealReductive.UnitaryRankTwoNormalOrbital

/-! # Odd normal limits at a simple angular wall -/

open Filter Function Langlands.Shimura Matrix MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

private theorem iteratedDeriv_even_odd_zero {g : ℝ → ℂ} (hg : Function.Even g) (j : ℕ) :
    iteratedDeriv (2 * j + 1) g 0 = 0 := by
  have h : (fun t => g (-t)) = g := funext hg
  have he := iteratedDeriv_comp_neg (2 * j + 1) g 0
  rw [h, neg_zero, pow_succ, pow_mul] at he
  norm_num at he
  linear_combination (1 / 2 : ℂ) * he

private theorem exists_tendsto_iteratedDeriv_mul_even {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f ({0} : Set ℝ)ᶜ)
    (hB : ∀ q, IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ)) (norm ∘ iteratedDeriv q f))
    (hO : ∀ q, ∃ c : ℂ, Tendsto (iteratedDeriv (2 * q + 1) f) (𝓝[≠] (0 : ℝ)) (𝓝 c))
    (hg : ContDiff ℝ ∞ g) (hgE : Function.Even g) (j : ℕ) :
    ∃ c : ℂ, Tendsto (iteratedDeriv (2 * j + 1) (f * g)) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  let q := 2 * j + 1
  have hgT (k : ℕ) : Tendsto (iteratedDeriv k g) (𝓝[≠] (0 : ℝ))
      (𝓝 (iteratedDeriv k g 0)) :=
    (hg.continuous_iteratedDeriv k (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let term (i : ℕ) (t : ℝ) :=
    (q.choose i : ℂ) * (iteratedDeriv i f t * iteratedDeriv (q - i) g t)
  have hterm (i : ℕ) : ∃ c : ℂ, Tendsto (term i) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    change ∃ c : ℂ, Tendsto (fun t =>
      (q.choose i : ℂ) * (iteratedDeriv i f t * iteratedDeriv (q - i) g t)) _ (𝓝 c)
    by_cases hi : i ≤ q
    · by_cases hoi : Odd i
      · rcases hoi.exists_bit1 with ⟨k, hk⟩
        obtain ⟨c, hc⟩ := hO k
        rw [← hk] at hc
        exact ⟨_, tendsto_const_nhds.mul (hc.mul (hgT (q - i)))⟩
      · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hoi
        have hqi : q - i = 2 * (j - k) + 1 := by dsimp [q] at *; omega
        have hzero : iteratedDeriv (q - i) g 0 = 0 := by
          rw [hqi, iteratedDeriv_even_odd_zero hgE]
        have hlim := isBoundedUnder_le_mul_tendsto_zero (hB i) (hzero ▸ hgT (q - i))
        exact ⟨_, tendsto_const_nhds.mul hlim⟩
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]
  choose c hc using hterm
  refine ⟨_, (tendsto_finsetSum (Finset.range (q + 1)) (fun i _ => hc i)).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : t ≠ 0)
  have hq : (q : ℕ∞ω) ≤ ∞ := (fun k : ℕ => show (k : ℕ∞ω) ≤ ∞ by simp) q
  rw [iteratedDeriv_mul ((hf.contDiffAt (isOpen_ne.mem_nhds ht)).of_le hq)
    (hg.contDiffAt.of_le hq)]
  simp only [term, mul_assoc]

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "Angles" => TorusAngles ι n
local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p

/-- Restrict the weighted Lie orbital integral to the line normal to the
indicated wall through the reference angle. -/
def unitaryLieWallNormalOrbital (μ : Measure G) (F : A → ℂ) (θ : Angles)
    (i : ι) (k l : Fin n) (t : ℝ) : ℂ :=
  unitaryWeightedLieOrbital μ F (θ + t • unitaryLieWallNormal i k l)

private local instance (m s : ℕ) : MeasurableSpace (signatureUnitary m s) := borel _
private local instance (m s : ℕ) : BorelSpace (signatureUnitary m s) := ⟨rfl⟩

set_option maxHeartbeats 600000 in
/-- The two sides of a simple angular wall have common limits for all odd
normal derivatives of the weighted Lie orbital integral. -/
theorem tendsto_iteratedDeriv_unitaryLieWallNormalOrbital_odd
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) {θ : Angles} {i : ι} {k l : Fin n}
    (hkl : k < l) (hθ : θ ∈ unitaryLieSimpleWall i k l)
    (hcirc : ∀ j a b, circlePoint (θ (j, a)) = circlePoint (θ (j, b)) → θ (j, a) = θ (j, b))
    (q : ℕ) : ∃ c : ℂ, Tendsto (iteratedDeriv (2 * q + 1) (unitaryLieWallNormalOrbital μ F θ i k l))
      (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  let d (j : ι) (a : Fin n) := circlePoint (θ (j, a))
  have hd : ∀ j a b, d j a = d j b ↔ θ (j, a) = θ (j, b) :=
    fun j a b => ⟨hcirc j a b, congrArg circlePoint⟩
  let b : UnitaryBlockIndex d := ⟨i, unitaryClusterLabel (d i) k⟩
  let m (j : UnitaryBlockIndex d) := unitaryClusterSize (d j.1) j.2
  let s (j : UnitaryBlockIndex d) := unitaryClusterSignature (d j.1) (p j.1) j.2
  let ν (j : UnitaryBlockIndex d) := signatureTraceHaar (m j) (s j)
  let (j : UnitaryBlockIndex d) : SigmaFinite (ν j) := by dsimp [ν]; infer_instance
  let (j : UnitaryBlockIndex d) : (ν j).IsHaarMeasure := by dsimp [ν]; infer_instance
  let (j : UnitaryBlockIndex d) : (ν j).IsMulRightInvariant := by dsimp [ν]; infer_instance
  let η := unitaryBlockFactorProductMeasure d p ν
  let : η.IsHaarMeasure := isHaarMeasure_unitaryBlockFactorProductMeasure d p ν
  let : η.IsMulRightInvariant := isMulRightInvariant_unitaryBlockFactorProductMeasure d p ν
  obtain ⟨W, hW, hWS, hnear⟩ := exists_unitaryBlockLieCentralizerDescent μ hcirc hF hS η
  let W₂ := W ∘ unitarySingleBlockMatrix d b
  have ⟨hW₂, hW₂S⟩ := unitarySingleBlockMatrix_test d b hW hWS
  let N := unitaryLieWallNormal i k l
  let v := unitaryBlockAngleEquiv d N b.1 b.2
  obtain ⟨hm, hcoord⟩ := unitaryLieSimpleWall_blockCoordinates hθ hd hkl
  have hv (a : Fin 2) : v ((finCongr hm).symm a) = if a = 0 then 1 else -1 := by
    change unitaryLieWallNormal i k l
      (i, unitaryClusterCoordinates (d i) ⟨b.2, (finCongr hm).symm a⟩) = _
    rw [hcoord]
    split_ifs
    · exact unitaryLieWallNormal_left hkl
    · exact unitaryLieWallNormal_right hkl
  let f := unitarySignatureWeightedLineOrbital (s := s b) W₂ v
  let c := (∏ j ∈ Finset.univ.erase b, ν j univ).toReal
  let g (t : ℝ) := (c : ℂ) * unitaryLieWallVandermonde i k l (θ + t • N)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul
    ((contDiff_unitaryLieWallVandermonde i k l).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hgE : Function.Even g := fun t => congrArg ((c : ℂ) * ·)
    (unitaryLieWallVandermonde_wallNormal_even hkl hθ.1 t)
  have hline : Tendsto (fun t : ℝ => t • N) (𝓝 0) (𝓝 (0 : Angles)) := by
    have hcont : Continuous (fun t : ℝ => t • N) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  have he : unitaryLieWallNormalOrbital μ F θ i k l =ᶠ[𝓝[≠] (0 : ℝ)] f * g := by
    have hnear' := hline.eventually hnear
    filter_upwards [hnear'.filter_mono nhdsWithin_le_nhds,
      eventually_unitaryLieRegularAngles_wallNormal hθ hkl] with t ht htreg
    have hzero (j : UnitaryBlockIndex d) (hj : j ≠ b) :
        unitaryBlockAngleEquiv d (t • N) j.1 j.2 = 0 := by
      rw [map_smul]
      change t • unitaryBlockAngleEquiv d N j.1 j.2 = 0
      rw [unitaryLieSimpleWall_normal_otherBlocks hθ hd j.1 j.2 hj, smul_zero]
    have hdiag : unitaryBlockAngleMatrices d (unitaryBlockAngleEquiv d (t • N)) b.1 b.2 =
        Matrix.diagonal (fun a => ((t * v a : ℝ) : ℂ) * Complex.I) := by
      rw [map_smul]
      rfl
    change unitaryLieVandermonde (θ + t • N) * unitaryLieTorusOrbitGroupIntegral μ F
      (θ + t • N) = f t * g t
    rw [← ht htreg, unitaryBlockLieOrbitalIntegral_eq_singleBlock d p ν b hW.continuous hzero,
      hdiag, unitaryLieVandermonde_wallNormal hkl hθ.1]
    simp only [g, f, unitarySignatureWeightedLineOrbital, W₂, Function.comp_apply, ν]
    dsimp only [c, ν]
    rw [Complex.real_smul]
    ring
  have he' : unitaryLieWallNormalOrbital μ F θ i k l =ᶠ[𝓝 (0 : ℝ)] f * g := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
    by_cases ht0 : t = 0
    · subst t
      have h0 : unitaryLieVandermonde θ = 0 := by
        rw [unitaryLieVandermonde_eq_mul_wallVandermonde i hkl, hθ.1]
        simp
      simp [unitaryLieWallNormalOrbital, unitaryWeightedLieOrbital, h0, f,
        unitarySignatureWeightedLineOrbital]
    · exact ht ht0
  obtain ⟨hf, hB, hO⟩ := unitarySignatureWeightedLineOrbital_rankTwo hm hv hW₂ hW₂S
  obtain ⟨L, hL⟩ := exists_tendsto_iteratedDeriv_mul_even hf hB hO hg hgE q
  exact ⟨L, hL.congr' ((he'.iteratedDeriv _).symm.filter_mono nhdsWithin_le_nhds)⟩

theorem tendsto_unitaryWeightedLieOrbital_wallNormal_odd
    (μ : Measure G) [μ.IsHaarMeasure] {F : A → ℂ} (hF : ContDiff ℝ ∞ F)
    (hS : HasCompactSupport F) {θ : Angles} {i : ι} {k l : Fin n}
    (hkl : k < l) (hθ : θ ∈ unitaryLieSimpleWall i k l)
    (hcirc : ∀ j a b, circlePoint (θ (j, a)) = circlePoint (θ (j, b)) → θ (j, a) = θ (j, b))
    (q : ℕ) :
    ∃ c : ℂ, Tendsto (fun t : ℝ => iteratedFDeriv ℝ (2 * q + 1) (unitaryWeightedLieOrbital μ F)
      (θ + t • unitaryLieWallNormal i k l) (fun _ => unitaryLieWallNormal i k l))
      (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
  obtain ⟨c, hc⟩ := tendsto_iteratedDeriv_unitaryLieWallNormalOrbital_odd μ hF hS hkl hθ hcirc q
  refine ⟨c, hc.congr' ?_⟩
  filter_upwards [eventually_unitaryLieRegularAngles_wallNormal hθ hkl] with t ht
  exact iteratedDeriv_affineLine isOpen_unitaryLieRegularAngles (fun x hx =>
    (contDiffAt_unitaryWeightedLieOrbital μ hF hS hx).contDiffWithinAt) ht _

end

end Langlands.RealReductive
