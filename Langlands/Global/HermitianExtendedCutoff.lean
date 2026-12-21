import Langlands.Global.HermitianExtendedDiscrepancy
import Langlands.Global.FourierPositiveBump

/-! # Product majorants on extended Hermitian spaces -/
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

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "μ₀" => planeHaar e
local notation "Q" => adelicPlanePhase θ c
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance

/-- A product of a real block test, two copies of a real coefficient test and
an arbitrary finite test. -/
def planeProductTest (w₀ : (ι → A) → ℝ) (p : A → ℝ) (φ : Xf → ℂ) (z : Z) : ℂ :=
  ((w₀ z.1.1 * (p z.1.2.1 * p z.1.2.2) : ℝ) : ℂ) * φ z.2

private def hyperbolicCharacter (t : symmetricFrequency θ) (y z : A) : Circle :=
  (Q t ((0, y, z), 0))⁻¹

omit [Module.Finite ℚ D] in
private theorem hyperbolicCharacter_add (t : symmetricFrequency θ) (y x z : A) :
    hyperbolicCharacter θ c t y (x + z) = hyperbolicCharacter θ c t y x * hyperbolicCharacter θ c t y z := by
  simp only [hyperbolicCharacter, adelicPlanePhase, planeTraceValue, extendedFramePair, diagonalPair, Pi.zero_apply, Finset.sum_const_zero, map_zero,
    zero_mul, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, map_add, add_mul, mul_add]
  rw [add_add_add_comm, ← mul_inv, ← splitCharacter_add, add_zero]

omit [Module.Finite ℚ D] in
private theorem phase_split (t : symmetricFrequency θ) (x : ι → A) (y z : A) (v : Xf) :
    (Q t ((x, y, z), v))⁻¹ = (Q t ((x, 0, 0), 0))⁻¹ * hyperbolicCharacter θ c t y z * (Q t (0, v))⁻¹ := by
  simp only [hyperbolicCharacter, adelicPlanePhase, planeTraceValue, extendedFramePair, diagonalPair, Pi.zero_apply, Finset.sum_const_zero, Prod.fst_zero,
    Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← mul_inv, ← splitCharacter_add, ← splitCharacter_add]
  simp only [add_zero, zero_add, mul_add, map_add]

/-- Damping the middle variable by a continuous factor in the unit interval
can only decrease the modulus of a phase coefficient. -/
theorem norm_planePhaseIntegral_cutoff (dx : Measure A) [dx.IsAddHaarMeasure]
    (w₀ : (ι → A) → ℝ) (p : A → ℝ) (hc : Continuous p) (hs : HasCompactSupport p) (hn : ∀ x, 0 ≤ p x)
    (hp : HasNonnegativeFourier dx p) (φ : Xf → ℂ) (u : A → ℝ)
    (hu : Continuous u) (hb : ∀ y, u y ∈ Icc (0 : ℝ) 1) (t : symmetricFrequency θ) :
    ‖planePhaseIntegral e θ c (fun z => (u z.1.2.1 : ℂ) * planeProductTest w₀ p φ z) t‖ ≤
      ‖planePhaseIntegral e θ c (planeProductTest w₀ p φ) t‖ := by
  let dw : Measure (ι → A) := addHaar
  let : dw.IsAddHaarMeasure := inferInstanceAs (addHaar (G := ι → A)).IsAddHaarMeasure
  let ν : Measure Xf := addHaar
  let : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Xf)).IsAddHaarMeasure
  let ρ := (dw.prod (dx.prod dx)).prod ν
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dw.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F₀ : (ι → A) → ℂ := fun x => (w₀ x : ℂ) * (((Q t ((x, 0, 0), 0))⁻¹ : Circle) : ℂ)
  let H : Xf → ℂ := fun v => φ v * (((Q t (0, v))⁻¹ : Circle) : ℂ)
  let G := fun (q : A → ℝ) (w : A × A) =>
    ((q w.1 * p w.2 : ℝ) : ℂ) * (hyperbolicCharacter θ c t w.1 w.2 : ℂ)
  have he (q : A → ℝ) (f : Z → ℂ) (hf : ∀ z, f z =
      ((w₀ z.1.1 * (q z.1.2.1 * p z.1.2.2) : ℝ) : ℂ) * φ z.2) :
      (∫ z, f z * (((Q t z)⁻¹ : Circle) : ℂ) ∂ρ) =
        ((∫ x, F₀ x ∂dw) * ∫ w, G q w ∂dx.prod dx) * ∫ v, H v ∂ν := by
    rw [← integral_prod_mul, ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨⟨x, y, z⟩, v⟩
    dsimp only
    rw [phase_split]
    simp only [hf, G, F₀, H, Circle.coe_mul, Complex.ofReal_mul]
    ring
  have hχ : Continuous (fun w : A × A => hyperbolicCharacter θ c t w.1 w.2) :=
    ((continuous_adelicPlanePhase θ c t).comp
      ((continuous_const.prodMk continuous_id').prodMk continuous_const)).inv
  have hle : ‖∫ w, G (fun y => u y * p y) w ∂dx.prod dx‖ ≤ ‖∫ w, G p w ∂dx.prod dx‖ :=
    hp.norm_integral_cutoff dx hc hs p hc hs hn u hu hb _ hχ (hyperbolicCharacter_add θ c t)
  unfold planePhaseIntegral
  rw [isAddLeftInvariant_eq_smul μ₀ ρ, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, norm_smul, norm_smul, he (fun y => u y * p y) _ (fun z => by
      simp only [planeProductTest, Complex.ofReal_mul]; ring), he p (planeProductTest w₀ p φ) (fun _ => rfl),
    norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr


variable [IsSimpleRing D] [Nonempty ι] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hc hu hθ hd in
/-- A product majorant with absolutely summable phase coefficients and a
Fourier-positive bump in the hyperbolic pair. -/
theorem exists_planeProductTest_majorant (dx : Measure A) [dx.IsAddHaarMeasure]
    (f : Z → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ (w : (ι → A) → ℝ) (p : A → ℝ), Continuous p ∧ HasCompactSupport p ∧ (∀ x, 0 ≤ p x) ∧
      HasNonnegativeFourier dx p ∧ ∃ φ : Xf → ℂ, Integrable (planeProductTest w p φ) μ₀ ∧
        Summable (planePhaseIntegral e θ c (planeProductTest w p φ)) ∧
        ∀ z, ‖f z‖ ≤ (planeProductTest w p φ z).re := by
  let dw : Measure (ι → A) := addHaar
  let : dw.IsAddHaarMeasure := inferInstanceAs (addHaar (G := ι → A)).IsAddHaarMeasure
  have hK := hs.isCompact.image continuous_fst
  obtain ⟨w, hw, hws, hwn, hwp, -⟩ := exists_fourier_positive_bump dw (hK.image continuous_fst)
  obtain ⟨p, hp, hps, hn, hpos, hFour⟩ := exists_fourier_positive_bump dx
    ((hK.image continuous_snd.fst).union (hK.image continuous_snd.snd))
  obtain ⟨U,hU,ho,hsub⟩ := exists_compact_open_plane_subgroup (hs.isCompact.image continuous_snd)
  let g : X → ℝ := fun x => w x.1 * (p x.2.1 * p x.2.2)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (hw.comp contDiff_fst).mul ((hp.comp contDiff_snd.fst).mul (hp.comp contDiff_snd.snd))
  have hpos' (z : Z) (hz : z ∈ tsupport f) : 0 < g z.1 := by
    have hx : z.1 ∈ Prod.fst '' tsupport f := mem_image_of_mem _ hz
    exact mul_pos (hwp _ (mem_image_of_mem _ hx))
      (mul_pos (hpos _ (.inl (mem_image_of_mem _ hx))) (hpos _ (.inr (mem_image_of_mem _ hx))))
  obtain ⟨M,hM⟩ := hs.isCompact.bddAbove_image
    (hf.norm.continuousOn.div (hg.continuous.comp continuous_fst).continuousOn
      (fun z hz => (hpos' z hz).ne'))
  let a := max M 0
  let φ := (U : Set Xf).indicator (fun _ => (a : ℂ))
  let v := fun x : X => ((g x * a : ℝ) : ℂ)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := Complex.ofRealCLM.contDiff.comp (hg.mul contDiff_const)
  have hvs : HasCompactSupport v := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hws.isCompact.prod (hps.isCompact.prod hps.isCompact))
    intro x hx
    exact ⟨subset_tsupport _ (fun h => hx (by simp [v, g, h])),
      subset_tsupport _ (fun h => hx (by simp [v, g, h])),
      subset_tsupport _ (fun h => hx (by simp [v, g, h]))⟩
  have he : planeProductTest w p φ = compactOpenPlaneTest U (hvs.toSchwartzMap hv) := by
    funext z
    change (g z.1 : ℂ) * φ z.2 = (Prod.snd ⁻¹' (U : Set Xf)).indicator (v ∘ Prod.fst) z
    by_cases hz : z.2 ∈ U <;> simp [v, φ, hz]
  have hW : IsPlaneWignerTest e θ c (planeProductTest w p φ) := by
    rw [he]
    exact isPlaneWignerTest_of_schwartzBruhat e θ c hc hu _
      (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e U hU ho _))
  refine ⟨w,p,hp.continuous,hps,hn,hFour,φ,hW.1.2.1,
    summable_planePhaseIntegral_wigner e θ c hc hu hθ hd _ hW,fun z => ?_⟩
  change ‖f z‖ ≤ ((g z.1 : ℂ) * φ z.2).re
  by_cases hz : z ∈ tsupport f
  · have hz' : z.2 ∈ (U : Set Xf) := hsub (mem_image_of_mem _ hz)
    rw [show φ z.2 = a from indicator_of_mem hz' _, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    exact (div_le_iff₀ (hpos' z hz)).mp ((hM (mem_image_of_mem _ hz)).trans (le_max_left _ _))
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    by_cases hz' : z.2 ∈ (U : Set Xf)
    · rw [show φ z.2 = a from indicator_of_mem hz' _, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (mul_nonneg (hwn _) (mul_nonneg (hn _) (hn _))) (le_max_right _ _)
    · simp [φ, hz']

end Langlands.Global.WeilSiegel
