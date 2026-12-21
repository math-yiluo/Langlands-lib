import Langlands.Global.HermitianExtendedInvariance
import Langlands.Global.HermitianFiniteCutoff

/-! # The Hermitian phase identity on rectangles with compact middle factor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter _root_.Topology
variable {r : ℕ}
variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace F :=
  (planeCoefficientCoordinates (D := D) Af).symm.totallyDisconnectedSpace
local notation "Y" => (Fin r → Af)
local notation "Wf" => (ι → F)
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e

/-- The inverse phase character restricted to the finite hyperbolic plane. -/
def finiteHyperbolicPhase (t : symmetricFrequency θ) (y z : F) : Circle :=
  (Q t (0, (0,y,z)))⁻¹

omit [Module.Finite ℚ D] in
theorem finiteHyperbolicPhase_add (t : symmetricFrequency θ) (y x z : F) :
    finiteHyperbolicPhase θ c t y (x + z) = finiteHyperbolicPhase θ c t y x * finiteHyperbolicPhase θ c t y z := by
  simp only [finiteHyperbolicPhase, adelicPlanePhase, planeTraceValue, extendedFramePair, diagonalPair, Pi.zero_apply, Finset.sum_const_zero, map_zero,
    zero_mul, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, map_add, add_mul, mul_add]
  rw [add_add_add_comm, ← mul_inv, ← splitCharacter_add, add_zero]

omit [Module.Finite ℚ D] in
private theorem phase_split (t : symmetricFrequency θ) (v : X) (x : Wf) (y z : F) :
    (Q t (v,(x,y,z)))⁻¹ = (Q t (v,0))⁻¹ * ((Q t (0,(x,0,0)))⁻¹ * finiteHyperbolicPhase θ c t y z) := by
  simp only [finiteHyperbolicPhase, adelicPlanePhase, planeTraceValue, extendedFramePair, diagonalPair, Pi.zero_apply, Finset.sum_const_zero, Prod.fst_zero,
    Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← mul_inv, ← splitCharacter_add, ← splitCharacter_add]
  simp only [add_zero, zero_add, mul_add, map_add]


/-- A rectangle with first factor `T`, middle factor `K` and last factor `U`. -/
def extendedRectangleTest (T : Set Wf) (K : Set F) (U : AddSubgroup F) (φ : SchwartzMap X ℂ) : Z → ℂ :=
  compactOpenPlaneTest (T ×ˢ K ×ˢ (U : Set F)) φ

/-- The factor containing the real integral and the Haar normalization is
independent of both varying finite sets. -/
theorem planePhaseIntegral_extendedRectangle (δ : Measure Wf) [δ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (U : AddSubgroup F) (hU : IsCompact (U : Set F)) (φ : SchwartzMap X ℂ)
    (t : symmetricFrequency θ) :
    ∃ C : ℂ, ∀ (T : Set Wf) (K : Set F), MeasurableSet T → MeasurableSet K →
      planePhaseIntegral e θ c (extendedRectangleTest T K U φ) t = C *
        ((∫ x in T, (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ) ∂δ) *
          ∫ w in K ×ˢ (U : Set F), (finiteHyperbolicPhase θ c t w.1 w.2 : ℂ) ∂ν.prod ν) := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (δ.prod (ν.prod ν))
  let : (ν.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (δ.prod (ν.prod ν)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let f₀ := fun v : X => φ v * (((Q t (v,0))⁻¹ : Circle) : ℂ)
  let G := fun x : Wf => (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ)
  let H := fun w : F × F => (finiteHyperbolicPhase θ c t w.1 w.2 : ℂ)
  obtain ⟨k, hk⟩ : ∃ k : NNReal, μ₀ = k • ρ := ⟨_, isAddLeftInvariant_eq_smul μ₀ ρ⟩
  refine ⟨((k : ℝ) : ℂ) * ∫ v, f₀ v ∂dx, ?_⟩
  intro T W ht hw
  have he :
      (∫ z, compactOpenPlaneTest (T ×ˢ W ×ˢ (U : Set F)) φ z *
        (((Q t z)⁻¹ : Circle) : ℂ) ∂ρ) = (∫ v, f₀ v ∂dx) *
        ((∫ x in T, G x ∂δ) * ∫ w in W ×ˢ (U : Set F), H w ∂ν.prod ν) := by
    rw [← setIntegral_prod_mul, ← integral_indicator (ht.prod (hw.prod hU.measurableSet)),
      ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨v,x,y,z⟩
    change compactOpenPlaneTest _ φ (v,x,y,z) * _ = f₀ v * _
    rw [phase_split]
    by_cases h : (x,y,z) ∈ T ×ˢ W ×ˢ (U : Set F)
    · simp only [compactOpenPlaneTest, indicator_of_mem (show (v,x,y,z) ∈ Prod.snd ⁻¹'
        (T ×ˢ W ×ˢ (U : Set F)) from h),indicator_of_mem h, Function.comp_apply,
        f₀,G,H,Circle.coe_mul,mul_assoc]
    · simp [compactOpenPlaneTest,h]
  unfold planePhaseIntegral extendedRectangleTest
  rw [hk, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, he, mul_assoc]

/-- Shrinking the middle factor inside the lattice decreases the absolute
phase integral for any fixed measurable first factor. -/
theorem norm_planePhaseIntegral_extendedRectangle (T : Set Wf) (ht : MeasurableSet T)
    (U : AddSubgroup F) (hU : IsCompact (U : Set F))
    {S : Set F} (hs : S ⊆ U) (hm : MeasurableSet S) (φ : SchwartzMap X ℂ)
    (t : symmetricFrequency θ) :
    ‖planePhaseIntegral e θ c (extendedRectangleTest T S U φ) t‖ ≤
    ‖planePhaseIntegral e θ c (extendedRectangleTest T U U φ) t‖ := by
  let ν : Measure F := addHaar
  let : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := F)).IsAddHaarMeasure
  let δ : Measure Wf := addHaar
  let : δ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Wf)).IsAddHaarMeasure
  obtain ⟨C,he⟩ := planePhaseIntegral_extendedRectangle e θ c δ ν U hU φ t
  have hc : Continuous (fun w : F × F => finiteHyperbolicPhase θ c t w.1 w.2) :=
    ((continuous_adelicPlanePhase θ c t).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).inv
  have hle := norm_integral_character_cutoff ν U hU _ hc (finiteHyperbolicPhase_add θ c t) hs
  rw [he T S ht hm,he T U ht hU.measurableSet,norm_mul,norm_mul,norm_mul,norm_mul]
  gcongr


variable [IsSimpleRing D] [Nonempty ι] (hfix : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
private theorem integral_of_open_extendedRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneKernelLimit e θ c b ξ m)
    {T : Set Wf} (htc : IsCompact T) (hto : IsOpen T)
    (U : AddSubgroup F) (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {K : Set F} (hk : IsCompact K) (hko : IsOpen K) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := extendedRectangleTest T K U φ
    (Integrable f μ₀ ∧ Summable (planePhaseIntegral e θ c f)) ∧ Integrable f ξ ∧
      (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  let S := T ×ˢ K ×ˢ (U : Set F)
  have hs : IsCompact S := htc.prod (hk.prod hc)
  have hs' : IsOpen S := hto.prod (hko.prod ho)
  have hf : IsPlaneWignerTest e θ c (compactOpenPlaneTest S φ) :=
    isPlaneWignerTest_of_schwartzBruhat e θ c hfix hu _
      (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e S hs hs' φ))
  refine ⟨⟨hf.1.2.1,summable_planePhaseIntegral_wigner e θ c hfix hu hθ hd _ hf⟩,
    (hl.choose_spec.2 _ hf.1.1 ?_).1,hl.integral_eq_phase e θ c b hfix hu hθ hd _ hf⟩
  apply HasCompactSupport.of_support_subset_isCompact (hφ.isCompact.prod hs)
  intro z hz
  have hz' : z.2 ∈ S := by
    by_contra hn
    exact hz (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' S from hn) _)
  refine ⟨subset_tsupport _ ?_, hz'⟩
  change (Prod.snd ⁻¹' S).indicator (φ ∘ Prod.fst) z ≠ 0 at hz
  rwa [indicator_of_mem (show z ∈ Prod.snd ⁻¹' S from hz')] at hz

include hfix hu hθ hd in
/-- The kernel identity extends from compact open finite factors to arbitrary
compact middle factors with independently varying compact open first factor. -/
theorem IsPlaneKernelLimit.integral_extendedRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneKernelLimit e θ c b ξ m)
    {T : Set Wf} (htc : IsCompact T) (hto : IsOpen T)
    (U : AddSubgroup F) (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {K : Set F} (hk : IsCompact K) (hs : K ⊆ U) (φ : SchwartzMap X ℂ)
    (hφ : HasCompactSupport φ) :
    let f := extendedRectangleTest T K U φ
    Integrable f ξ ∧ (∫ x, f x ∂ξ) = m * phaseIntegralSeries μ₀ Q f := by
  intro f
  obtain ⟨V,hv,ht⟩ := compactOpenApproximation hc ho hk hs
  let g := fun n => extendedRectangleTest T (V n) U φ
  let f₀ := extendedRectangleTest T U U φ
  obtain ⟨hF,hF',-⟩ := integral_of_open_extendedRectangle e θ c b hfix hu hθ hd hl htc hto U hc ho hc ho φ hφ
  have hg (n : ℕ) := integral_of_open_extendedRectangle e θ c b hfix hu hθ hd hl htc hto U hc ho
    (hv n).1 (hv n).2.1 φ hφ
  have he : f = ((fun z : Z => z.2.2.1) ⁻¹' K).indicator f₀ := by
    funext z
    by_cases hz : z.2.2.1 ∈ K
    · simp [f,f₀,extendedRectangleTest,compactOpenPlaneTest,indicator,hz,hs hz]
    · simp [f,f₀,extendedRectangleTest,compactOpenPlaneTest,indicator,hz]
  refine ⟨he.symm ▸ hF'.indicator ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    hk.measurableSet), ?_⟩
  have hlim (z : Z) : Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht z.2.2.1] with n hn
    simp [f,g,extendedRectangleTest,compactOpenPlaneTest,indicator,hn]
  have hb (n : ℕ) (z : Z) : ‖g n z‖ ≤ ‖f₀ z‖ := by
    by_cases hz : z.2.2.1 ∈ V n
    · simp [g,f₀,extendedRectangleTest,compactOpenPlaneTest,indicator,hz,(hv n).2.2 hz]
    · simp [g,f₀,extendedRectangleTest,compactOpenPlaneTest,indicator,hz]
  have h0 (ρ : Measure Z) (hi : Integrable f₀ ρ) (hi' : ∀ n, Integrable (g n) ρ) :
      Tendsto (fun n => ∫ z, g n z ∂ρ) atTop (𝓝 (∫ z, f z ∂ρ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hi' n).aestronglyMeasurable) hi.norm
      (fun n => ae_of_all _ (hb n)) (ae_of_all _ hlim)
  have h1 (t : symmetricFrequency θ) : Tendsto (fun n => planePhaseIntegral e θ c (g n) t)
      atTop (𝓝 (planePhaseIntegral e θ c f t)) := by
    let p := fun z => (((Q t z)⁻¹ : Circle) : ℂ)
    have hp : Continuous p := continuous_subtype_val.comp (continuous_adelicPlanePhase θ c t).inv
    apply tendsto_integral_of_dominated_convergence _
      (fun n => (hg n).1.1.aestronglyMeasurable.mul hp.aestronglyMeasurable) hF.1.norm
    · exact fun n => ae_of_all _ fun z => by simpa [p] using hb n z
    · exact ae_of_all _ fun z => (hlim z).mul_const (p z)
  have h2 := tendsto_tsum_of_dominated_convergence hF.2.norm h1
    (Eventually.of_forall fun n => norm_planePhaseIntegral_extendedRectangle e θ c T htc.measurableSet U hc
      (hv n).2.2 (hv n).2.1.measurableSet φ)
  refine tendsto_nhds_unique (h0 ξ hF' fun n => (hg n).2.1) ?_
  exact (((h0 μ₀ hF.1 fun n => (hg n).1.1).add h2).const_mul m).congr fun n => (hg n).2.2.symm

end Langlands.Global.WeilSiegel
