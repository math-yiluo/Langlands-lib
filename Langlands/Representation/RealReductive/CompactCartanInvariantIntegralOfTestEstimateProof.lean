import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralOfTestEstimateStatement
import Langlands.Representation.RealReductive.CompactCartanTestReductionProof
import Langlands.Representation.RealReductive.SchwartzCompactApproximation
import Langlands.Representation.RealReductive.CompactCartanTestExtensionProof
import Langlands.Representation.RealReductive.CartanOrbitalContinuity
import Langlands.Representation.RealReductive.CompactCartanOrbitalConvergence

/-! # From compact-test estimates to regularity on an elliptic Cartan -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open RealReductiveGroup Filter _root_.Topology MeasureTheory MeasureTheory.Measure
  Langlands.QuotientIntegration Set
open scoped ENNReal NNReal
open private centralizingOrbitFunction_eq_comp_cartanConjOrbit from
  Langlands.Representation.RealReductive.CompactCartanOrbitalConvergence
open private norm_sphericalXiWeight from
  Langlands.Representation.RealReductive.CartanCharacterWeightIntegrability
open private length_eq_zero_of_elliptic from
  Langlands.Representation.RealReductive.CompactCartanTestReductionProof
open private continuous_of_smooth_zeroGroup from
  Langlands.Representation.RealReductive.CartanFourierCoefficientAnalytic

universe u v

private theorem compactApproximationInSubmodule :
    SchwartzSubmoduleCompactApproximationStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR d f
  obtain ⟨g, hg, hlim⟩ :=
    schwartzCompactApproximation A G R hR d f.val (mem_schwartzSubmodule_iff.mp f.2)
  let a : ℕ → schwartzSubmodule d := fun j =>
    ⟨g j, mem_schwartzSubmodule_iff.mpr (hg j).1⟩
  refine ⟨a, fun j => (hg j).2, ?_⟩
  rintro ⟨left, right, r⟩
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim left right r.val)
  rw [ENNReal.toReal_zero] at ht
  have hs : Tendsto (fun j => schwartzSeminormFamily d (left, right, r) (f - a j))
      atTop (𝓝 0) := ht
  refine hs.congr' (Eventually.of_forall fun j => ?_)
  rw [← neg_sub (a j) f, map_neg_eq_map]

section
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}
  (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
  (hP : R.IsCartanPositiveSystem h P) (d : R.IwasawaCoordinates)
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
  (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
  (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)

include hR hh hP μ μH hν in
set_option maxHeartbeats 1000000 in
private theorem integrable_weight_of_test_estimate
    (estimate : CompactCartanTestEstimateStatement.{u,v})
    (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P) :
    ∃ r : ℝ, 0 ≤ r ∧ Integrable (fun q =>
      ‖R.sphericalXiWeight d r (R.cartanConjOrbit hR hh.1.1 (q, x.val.1))‖) ν := by
  have hreg := isRegular_of_mem_rhoCoverRegularSet hR hh.1 hP
    (fun _ => R.finrank_cartanRootSpace_eq_one hh.1) hx
  let ψ := fun q => R.cartanConjOrbit hR hh.1.1 (q, x.val.1)
  have hc : Continuous ψ :=
    (R.continuous_cartanConjOrbit hR hh.1.1).comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,n,i,hC⟩ := estimate A G R hR h hh P hP d μ μH ν hν []
  obtain ⟨r,f,B,hr,hm,hpos,hdom,hf,hB⟩ := R.exists_sphericalXiWeight_majorants
    (connectedRealPointsInnerType A G R hR) d μ
    (fun j => (i j).1) (fun j => (i j).2.1) (fun j => (i j).2.2.val)
  let F (j : ℕ) : schwartzSubmodule d := ⟨fun g => (f j g : ℂ), (hf j).2.2⟩
  let D := ‖R.weylDenominator h P x‖
  have hD : 0 < D := norm_pos_iff.mpr (weylDenominator_ne_zero_of_isRegular hR hh.1 hP x hreg)
  let M := (C : ℝ) * ∑ k, (B k : ℝ)
  have hbound (j : ℕ) : (∫ q, f j (ψ q) ∂ν) ≤ M / D := by
    apply (le_div_iff₀' hD).mpr
    have he : ‖R.invariantIntegral h P ν (F j).val x‖ = D * ∫ q, f j (ψ q) ∂ν := by
      rw [invariantIntegral, realRootSign_eq_one_of_isEllipticCartan hh, Complex.ofReal_one,
        one_mul, norm_mul, cartanOrbitalIntegral, centralizingOrbitFunction_eq_comp_cartanConjOrbit
          hR hh.1.1 x.val.1]
      change D * ‖∫ q, (f j (ψ q) : ℂ) ∂ν‖ = _
      rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg (fun _ => hpos _ _))]
    rw [← he]
    refine (hC (F j) ((hf j).2.1.comp_left Complex.ofReal_zero) x hx).trans ?_
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    refine Finset.sum_le_sum fun k _ => ?_
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top (hB j k)).trans_eq (ENNReal.coe_toReal _)
  let : ν.Regular := hν.regular
  let : T2Space G := R.t2Space
  let : T2Space (LeftQuotient (R.cartanSubgroup h)) :=
    leftQuotient_t2Space _ (R.isClosed_cartanSubgroup h)
  have hi (j : ℕ) : Integrable (fun q => f j (ψ q)) ν := by
    obtain ⟨K,hK,hsub⟩ := R.exists_isCompact_cartanConjOrbit_support hR hh.1.1
      (isCompact_singleton (x := x.val.1)) (by rintro t rfl; exact hreg) (hf j).2.1
    apply ((hf j).1.comp hc).integrable_of_hasCompactSupport
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun q hq => hsub _ rfl q (subset_tsupport _ hq)) hK.isClosed
  let W := fun q => ‖R.sphericalXiWeight d r (ψ q)‖
  have hw : Continuous W := ((R.continuous_sphericalXiWeight d r).comp hc).norm
  refine ⟨r, hr, hw.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖W q‖ₑ ∂ν) < ⊤
  calc
    _ ≤ ∫⁻ q, ⨆ j, ENNReal.ofReal (f j (ψ q)) ∂ν := lintegral_mono fun q => by
      simpa only [W, enorm_norm] using hdom (ψ q)
    _ = ⨆ j, ENNReal.ofReal (∫ q, f j (ψ q) ∂ν) := by
      rw [lintegral_iSup' (fun j => (hi j).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun q _ _ hij => ENNReal.ofReal_le_ofReal (hm hij (ψ q)))]
      exact iSup_congr fun j =>
        (ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ fun _ => hpos _ _)).symm
    _ ≤ ENNReal.ofReal (M / D) := iSup_le fun j => ENNReal.ofReal_le_ofReal (hbound j)
    _ < ⊤ := ENNReal.ofReal_lt_top

include hR hh hP μ μH hν in
set_option maxHeartbeats 800000 in
private theorem limit_of_test_estimate (estimate : CompactCartanTestEstimateStatement.{u,v})
    (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P) :
    let L (f : schwartzSubmodule d) := R.invariantIntegral h P ν f.val x
    (∀ f g, L f - L g = L (f - g)) ∧
      ∀ (f : schwartzSubmodule d) (a : ℕ → schwartzSubmodule d),
        (∀ i, Tendsto (fun j => schwartzSeminormFamily d i (a j - f)) atTop (𝓝 0)) →
          Tendsto (fun j => L (a j)) atTop (𝓝 (L f)) := by
  obtain ⟨r, hr, hw⟩ := integrable_weight_of_test_estimate hR hh hP d μ μH ν hν estimate x hx
  let ψ := fun q => R.cartanConjOrbit hR hh.1.1 (q, x.val.1)
  let W := fun q => ‖R.sphericalXiWeight d r (ψ q)‖
  let B := schwartzSeminormFamily d ([], [], ⟨r,hr⟩)
  have hb (f : schwartzSubmodule d) (q) : ‖f.val (ψ q)‖ ≤ B f * W q := by
    unfold W
    rw [norm_sphericalXiWeight]
    exact HarishChandraSchwartz.norm_le_of_nu
      (fun g : R.zeroGroup => sphericalXi_pos d (g : G)) (fun g => R.cartanLength_nonneg (g : G))
      ((f.2.2 [] [] r hr).ne) (ψ q)
  have hc : Continuous ψ :=
    (R.continuous_cartanConjOrbit hR hh.1.1).comp (continuous_id.prodMk continuous_const)
  have hi (f : schwartzSubmodule d) : Integrable (fun q => f.val (ψ q)) ν :=
    (hw.const_mul (B f)).mono' ((continuous_of_smooth_zeroGroup f.2.1).comp hc).aestronglyMeasurable
      (ae_of_all _ (hb f))
  let J (f : schwartzSubmodule d) := ∫ q, f.val (ψ q) ∂ν
  have hsub (f g : schwartzSubmodule d) : J f - J g = J (f - g) :=
    (integral_sub (hi f) (hi g)).symm
  simp only [invariantIntegral, cartanOrbitalIntegral,
    centralizingOrbitFunction_eq_comp_cartanConjOrbit hR hh.1.1 x.val.1]
  refine ⟨fun f g => by rw [← mul_sub, hsub], ?_⟩
  intro f a ha
  apply Tendsto.const_mul
  change Tendsto (fun j => J (a j)) atTop (𝓝 (J f))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun j => B (a j - f) * ∫ q, W q ∂ν) atTop (𝓝 0) := by
    simpa using (ha ([], [], ⟨r,hr⟩)).mul_const (∫ q, W q ∂ν)
  refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) ht
  rw [hsub, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (hi _).norm (hw.const_mul _) (hb _))

end

set_option maxHeartbeats 800000 in
/-- The order-zero estimate gives absolute convergence on each regular orbit.
All word estimates together then pass to Schwartz functions by approximation. -/
theorem compactCartanInvariantIntegralOfTestEstimate :
    CompactCartanInvariantIntegralOfTestEstimateStatement.{u,v} := by
  intro estimate A _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν
  let L (f : schwartzSubmodule d) := R.invariantIntegral h P ν f.val
  have horb := limit_of_test_estimate hR hh hP d μ μH ν hν estimate
  have hsub (f g : schwartzSubmodule d) : EqOn (L f - L g) (L (f - g)) (R.rhoCoverRegularSet h P) :=
    fun x hx => (horb x hx).1 f g
  have hest := estimate A G R hR h hh P hP d μ μH ν hν
  have hext (f : schwartzSubmodule d) (hc : HasCompactSupport f.val) :
      ∃ E, R.IsRhoCoverSmoothOn h P (R.rhoCoverNoncompactRegularSet h P) E ∧
        EqOn E (L f) (R.rhoCoverRegularSet h P) := by
    obtain ⟨E,hs,heq⟩ := compactCartanTestExtension A G R hR h hh P hP d μ μH ν hν f hc
    exact ⟨E,hs,fun x hx => heq x hx⟩
  choose a hc ht using compactApproximationInSubmodule A G R hR d
  have hall (f : schwartzSubmodule d) :=
    extend_test_bounds hR hh.1 hP L hsub hext hest f (a f) (hc f) (ht f)
      (fun x hx => (horb x hx).2 f (a f) (ht f))
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨E,hs,heq⟩ := (hall ⟨f,hf⟩).1
    exact ⟨E,fun x hx => hs x (rhoCoverRegularSet_subset_noncompact hx),fun _ hx => heq hx⟩
  · intro w r _
    obtain ⟨C,n,i,hi⟩ := hest w
    refine ⟨C,n,fun k => (i k).1,fun k => (i k).2.1,fun k => (i k).2.2.val,?_⟩
    intro f hf E _ heq
    let F : schwartzSubmodule d := ⟨f,hf⟩
    have he' : EqOn E (L F) (R.rhoCoverRegularSet h P) := fun x hx => heq x hx
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [length_eq_zero_of_elliptic hR hh x.val.1, add_zero, Real.one_rpow, one_mul,
      rhoCoverWord_congr hR hh.1 hP isOpen_rhoCoverRegularSet he' w hx]
    refine (ENNReal.ofReal_le_ofReal ((hall F).2 w C i hi x hx)).trans ?_
    rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => apply_nonneg (schwartzSeminormFamily d (i k)) F)]
    refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
    exact ENNReal.ofReal_toReal_le
  · intro f hf
    obtain ⟨E,hs,heq⟩ := (hall ⟨f,hf⟩).1
    exact ⟨E,hs,fun _ hx => heq hx⟩

end Langlands.RealReductive
