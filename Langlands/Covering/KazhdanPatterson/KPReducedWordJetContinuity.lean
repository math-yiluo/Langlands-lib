import Langlands.Covering.KazhdanPatterson.KPReducedWordChartProfiles
import Langlands.Covering.KazhdanPatterson.KPWeightedChartJetProfiles
import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.GenuineBorelIwasawaHeightSmooth
import Langlands.Covering.GenuineArchimedeanChartProduct
import Langlands.Analysis.Meromorphic.LocalScalarMeromorphy

/-! # Compact chart jets of continued intertwiners -/

noncomputable section

open Filter Function MeasureTheory Metric NumberField Set TopologicalSpace
open Langlands.Analysis Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open scoped BigOperators Classical ContDiff Manifold Matrix.Norms.Operator NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K]
  {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "E∞" => kpPureArchimedeanSubgroup D
local notation "W" => ℝ × ℝ
local notation "V" => Fin r → ℂ
local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r
local notation "pr∞" => AdelicGL.infinite K r
local notation "prf" => AdelicGL.finite K r
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "I" => borelIntertwiningIntegral U
local notation "Jet[" L "," m "]" => compactTestJetSpace (F := ℂ) L m

private local instance : TopologicalSpace E := D.adelicTopology

private theorem contDiff_cutoff_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set Y} (hs : IsOpen s) {χ : Y → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ s) {f : Y → ℂ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ s
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hs.mem_nhds hx))
  · have hout : x ∉ tsupport χ := fun h => hx (hχs h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hout] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

private theorem contDiffOn_height_of_finite {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {s : Set Y} {a : Y → AdelicGL K r} {param : Y → V}
    (hparam : ContDiffOn ℝ ∞ param s)
    (ha : ContMDiffOn 𝓘(ℝ, Y) 𝓘∞ ∞ (fun x => coords (pr∞ (a x))) s)
    (b : FiniteAdelicGL K r) (hb : ∀ x ∈ s, prf (a x) = b) :
    ContDiffOn ℝ ∞ (fun x => borelIwasawaHeightCharacter (param x) (a x)) s := by
  let logNorm (x : Y) (i : Fin r) :=
    Real.log (((iwasawaNorm K r i (a x) : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hl : ContDiffOn ℝ ∞ logNorm s := by
    apply ((contMDiff_log_iwasawaNorm_slice (K := K) b).comp_contMDiffOn ha).contDiffOn.congr
    intro x hx
    simp only [logNorm, Function.comp_apply, ContinuousMulEquiv.symm_apply_apply,
      ← hb x hx, AdelicGL.pair_projections]
  unfold borelIwasawaHeightCharacter
  exact (ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_apply ℝ (fun _ : Fin r => ℝ) i).comp_contDiffOn hl)).mul
      ((contDiff_apply ℝ (fun _ : Fin r => ℂ) i).comp_contDiffOn hparam)).cexp

private theorem differentiable_height (a : AdelicGL K r) :
    Differentiable ℂ (fun ν : V => borelIwasawaHeightCharacter ν a) := by
  rw [show (fun ν : V => borelIwasawaHeightCharacter ν a) =
      (fun ν => borelHeightCharacter ν (exists_isBorelIwasawaDiagonal a).choose) from
    funext fun ν => borelIwasawaHeightCharacter_eq_borelHeightCharacter ν
      (exists_isBorelIwasawaDiagonal a).choose_spec]
  exact differentiable_borelHeightCharacter _

/-- The chart amplitude for a cutoff of the normalized intertwining integral.
The output height has the negative Weyl-transformed parameter. -/
def kpReducedWordChartAmplitude (P : KPReducedWordChartProfiles D)
    (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E) (lift : X → E) (χ : X → ℝ)
    (j : P.indices) (b : ((P.factors → W) × V) × X) : ℂ :=
  χ b.2 • (borelIwasawaHeightCharacter (-kpWeylParameter w b.1.2) (p (lift b.2 * g)) *
    flatBorelFamily p f b.1.2 (P.chart b.1.1 * lift b.2 * P.anchor g j))

include hOpen in
private theorem contDiff_kpReducedWordChartAmplitude (P : KPReducedWordChartProfiles D)
    (w : Equiv.Perm (Fin r)) {f : E → ℂ} (hf : IsArchimedeanSmooth p f) (g : E)
    {s : Set X} (hs : IsOpen s) {lift : X → E} (hLift : ContinuousOn lift s)
    {b : X → G∞} (hb : ContMDiffOn 𝓘(ℝ, X) 𝓘∞ ∞ b s)
    (hProj : ∀ x ∈ s, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm (b x)))
    {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ s) (j : P.indices) :
    ContDiff ℝ ∞ (kpReducedWordChartAmplitude D P w f g lift χ j) := by
  let := D.adelic_isTopologicalGroup hOpen
  let Z := ((P.factors → W) × V) × X
  let S : Set Z := Prod.snd ⁻¹' s
  have hS : IsOpen S := hs.preimage continuous_snd
  let e (z : Z) := P.chart z.1.1 * lift z.2 * P.anchor g j
  let e' (z : Z) := lift z.2 * g
  let a (z : Z) := coords (pr∞ (p (P.chart z.1.1)))
  have hfst : ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, P.factors → W) ∞ (fun z : Z => z.1.1) :=
    (contDiff_fst.comp contDiff_fst).contMDiff
  have hsnd : ContMDiff 𝓘(ℝ, Z) 𝓘(ℝ, X) ∞ (Prod.snd : Z → X) := contDiff_snd.contMDiff
  have ha : ContMDiff 𝓘(ℝ, Z) 𝓘∞ ∞ a := P.smoothProjection.comp hfst
  have hb' : ContMDiffOn 𝓘(ℝ, Z) 𝓘∞ ∞ (fun z : Z => b z.2) S :=
    hb.comp hsnd.contMDiffOn (fun _ hz => hz)
  have heArch : ContMDiffOn 𝓘(ℝ, Z) 𝓘∞ ∞ (fun z => coords (pr∞ (p (e z)))) S := by
    refine ((ha.contMDiffOn.mul hb').mul
      (contMDiffOn_const (c := coords (pr∞ (p (P.anchor g j)))))).congr ?_
    intro z hz
    simp only [e, a, Pi.mul_apply, map_mul, hProj z.2 hz, AdelicGL.infinite_ofInfinite,
      ContinuousMulEquiv.apply_symm_apply]
  have heArch' : ContMDiffOn 𝓘(ℝ, Z) 𝓘∞ ∞ (fun z => coords (pr∞ (p (e' z)))) S := by
    refine (hb'.mul (contMDiffOn_const (c := coords (pr∞ (p g))))).congr ?_
    intro z hz
    simp only [e', Pi.mul_apply, map_mul, hProj z.2 hz, AdelicGL.infinite_ofInfinite,
      ContinuousMulEquiv.apply_symm_apply]
  have hef (z : Z) (hz : z ∈ S) : prf (p (e z)) = prf (p (P.anchor g j)) := by
    simp only [e, map_mul, P.finiteProjection, hProj z.2 hz, AdelicGL.finite_ofInfinite, one_mul]
  have he'f (z : Z) (hz : z ∈ S) : prf (p (e' z)) = prf (p g) := by
    simp only [e', map_mul, hProj z.2 hz, AdelicGL.finite_ofInfinite, one_mul]
  have hν : ContDiff ℝ ∞ (fun z : Z => z.1.2) := contDiff_snd.comp contDiff_fst
  have hwν : ContDiff ℝ ∞ (fun z : Z => -kpWeylParameter w z.1.2) :=
    (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : Fin r => ℂ) (w⁻¹ i)).comp hν).neg
  have hh := contDiffOn_height_of_finite hν.contDiffOn heArch _ hef
  have hh' := contDiffOn_height_of_finite hwν.contDiffOn heArch' _ he'f
  have hP (y : P.factors → W) (_ : y ∈ univ) :
      p (P.chart y) = AdelicGL.ofInfinite K r ((coords).symm (coords (pr∞ (p (P.chart y))))) := by
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact (AdelicGL.pair_projections K r (p (P.chart y))).symm.trans
      (congrArg (AdelicGL.pair K r (pr∞ (p (P.chart y)))) (P.finiteProjection y))
  have hfE : ContDiffOn ℝ ∞ (fun z => f (e z)) S := by
    have h := hf.contDiffOn_comp_archimedeanLift_mul isOpen_univ hs
      P.smoothProjection.contMDiffOn hb P.chart.continuous.continuousOn hLift hP hProj 1 (P.anchor g j)
    simpa only [e, Function.comp_def, one_mul] using h.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun z (hz : z ∈ S) => ⟨mem_univ _, hz⟩)
  have hχS : tsupport (χ ∘ (Prod.snd : Z → X)) ⊆ S :=
    (tsupport_comp_subset_preimage χ continuous_snd).trans (preimage_mono hχs)
  change ContDiff ℝ ∞ (fun z : Z => χ z.2 •
    (borelIwasawaHeightCharacter (-kpWeylParameter w z.1.2) (p (e' z)) *
      flatBorelFamily p f z.1.2 (e z)))
  simp_rw [flatBorelFamily_eq_borelIwasawaHeightCharacter]
  exact contDiff_cutoff_smul hS (hχ.comp contDiff_snd) hχS (hh'.mul (hh.mul hfE))

/-- On every lifted archimedean chart, a cutoff of the continued section has
continuous compact jets of any finite order on the common regular domain. -/
theorem exists_continuousOn_kpContinuationCutoffJet (P : KPReducedWordChartProfiles D)
    (w : Equiv.Perm (Fin r)) {l : Fin r → ℝ} {f : E → ℂ} (hf : IsArchimedeanSmooth p f)
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hpos : ∀ ν : V, IsKPRegularParameter P.convergenceGap ν → ∀ i, 0 < (P.parameter i ν).re)
    (hExp : ∀ ν ∈ kpEisensteinConvergenceSet l, IsKPRegularParameter P.convergenceGap ν →
      ∀ (g : E) (q : E∞), I μ w (flatBorelFamily p f ν) (q.val * g) =
        ∑ j, P.coefficient ν g j * kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
          (fun y => flatBorelFamily p f ν (P.chart y * q.val * P.anchor g j)))
    (M : V → E → ℂ) (Dom : Set V)
    (hM : ∀ g, Meromorphic.IsMeromorphicOn 𝓘(ℂ, V) (fun ν => M ν g) Dom)
    (hMs : ∀ ν ∈ Dom, IsArchimedeanSmooth p (M ν))
    (hMc : IsKPIntertwiningContinuation p (I μ w) w f M)
    (g : E) {s : Set X} (hs : IsOpen s) {lift : X → E} (hLift : ContinuousOn lift s)
    {b : X → G∞} (hb : ContMDiffOn 𝓘(ℝ, X) 𝓘∞ ∞ b s)
    (hProj : ∀ x ∈ s, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm (b x)))
    (L : Compacts X) (m : ℕ) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ s) (hχL : tsupport χ ⊆ (L : Set X)) :
    ∃ F : V → Jet[L, m], ContinuousOn F Dom ∧
      ∀ ν ∈ Dom, ∀ x, compactTestJetEval L m x (F ν) = χ x • M ν (lift x * g) := by
  let := D.adelic_isTopologicalGroup hOpen
  have hχzero (x : X) (hx : x ∉ (L : Set X)) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχL h))
  have hSM (ν : V) (hν : ν ∈ Dom) : ContDiffOn ℝ ∞ (fun x => M ν (lift x * g)) s := by
    have h := ((hMs ν hν).rightTranslation g).contDiffOn_comp_archimedeanLift
      hs hb hLift hProj 1
    change ContDiffOn ℝ ∞ (fun x => M ν ((1 * lift x) * g)) s at h
    simpa only [one_mul] using h
  let F (ν : V) : Jet[L, m] := if hν : ν ∈ Dom then
    compactTestJet L m ⟨fun x => χ x • M ν (lift x * g),
      (contDiff_cutoff_smul hs hχ hχs (hSM ν hν)).of_le (by simp),
      fun x hx => by simp [hχzero x hx]⟩ else 0
  have hF (ν : V) (hν : ν ∈ Dom) (x : X) :
      compactTestJetEval L m x (F ν) = χ x • M ν (lift x * g) := by
    simp only [F, dite_eq_left hν, compactTestJetEval_apply]
    rfl
  refine ⟨F, ?_, hF⟩
  have hFM (x : X) : Meromorphic.IsMeromorphicOn 𝓘(ℂ, V)
      (fun ν => compactTestJetEval L m x (F ν)) Dom := by
    apply Meromorphic.IsMeromorphicOn.congr_domain ((hM (lift x * g)).mul_const (χ x : ℂ))
    intro z hz
    change compactTestJetEval L m x (F z) = M z (lift x * g) * (χ x : ℂ)
    rw [hF z hz x, Complex.real_smul, mul_comm]
  obtain ⟨R₀, hR₀⟩ := hMc
  let R₁ := max R₀ P.convergenceGap
  let C₀ := kpEisensteinConvergenceSet l ∩ {ν | IsKPRegularParameter R₁ ν}
  obtain ⟨hC₀, ν₁, hν₁⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₁
  intro ν₀ hν₀
  let R := dist ν₁ ν₀ + 1
  let C := ball ν₀ R ∩ C₀
  have hC : IsOpen C := isOpen_ball.inter hC₀
  have hne : C.Nonempty := ⟨ν₁, by change dist ν₁ ν₀ < dist ν₁ ν₀ + 1; linarith, hν₁⟩
  let B := kpReducedWordChartAmplitude D P w f g lift χ
  have hB (j : P.indices) : ContDiff ℝ ∞ (B j) :=
    contDiff_kpReducedWordChartAmplitude D hOpen P w hf g hs hLift hb hProj hχ hχs j
  have hBL (j : P.indices) (q : (P.factors → W) × V) :
      EqOn (fun x => B j (q, x)) 0 (L : Set X)ᶜ := fun x hx => by
    simp [B, kpReducedWordChartAmplitude, hχzero x hx]
  have hBz (j : P.indices) (y : P.factors → W) (x : X) :
      DifferentiableOn ℂ (fun ν => B j ((y, ν), x)) (ball ν₀ R) := by
    have hw : Differentiable ℂ (kpWeylParameter w) :=
      differentiable_pi.mpr fun i => differentiable_apply (w⁻¹ i)
    apply Differentiable.differentiableOn
    simp only [B, kpReducedWordChartAmplitude, flatBorelFamily_eq_borelIwasawaHeightCharacter]
    exact (((differentiable_height (p (lift x * g))).comp hw.neg).mul
      ((differentiable_height (p (P.chart y * lift x * P.anchor g j))).mul_const _)).const_smul (χ x)
  have hEq (ν : V) (hν : ν ∈ C ∩ Dom) (x : X) :
      compactTestJetEval L m x (F ν) =
        ∑ j, P.coefficient ν g j * kpWeightedChartIntegral P.place (fun i => P.parameter i ν)
          (fun y => B j ((y, ν), x)) := by
    rw [hF ν hν.2 x]
    by_cases hx : x ∈ s
    · let q : E∞ := ⟨lift x, by
        change prf (p (lift x)) = 1
        rw [hProj x hx, AdelicGL.finite_ofInfinite]⟩
      have hR (a : ℝ) (ha : a ≤ R₁) : IsKPRegularParameter a ν := fun i j hij =>
        lt_of_le_of_lt ha (hν.1.2.2 i j hij)
      obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (p (lift x * g))
      have hI := hR₀ ν (hR R₀ (le_max_left _ _)) _ (isFlatBorelFamily_flatBorelFamily p f)
        (lift x * g) t ht
      have hMν : M ν (lift x * g) =
          borelIwasawaHeightCharacter (-kpWeylParameter w ν) (p (lift x * g)) *
            I μ w (flatBorelFamily p f ν) (q.val * g) := by
        rw [borelIwasawaHeightCharacter_eq_borelHeightCharacter _ ht, borelHeightCharacter_neg]
        change _ = _ * I μ w (flatBorelFamily p f ν) (lift x * g)
        rw [hI, ← mul_assoc, inv_mul_cancel₀ (borelHeightCharacter_ne_zero _ _), one_mul]
      rw [hMν, hExp ν hν.1.2.1 (hR _ (le_max_right _ _)) g q, Complex.real_smul, ← mul_assoc,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold kpWeightedChartIntegral
      simp only [B, kpReducedWordChartAmplitude, Complex.real_smul]
      rw [← mul_assoc, mul_comm _ (P.coefficient ν g j), mul_assoc, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun y => by dsimp [q]; ring
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hχs ht))
      simp [B, kpReducedWordChartAmplitude, hχx, kpWeightedChartIntegral]
  have hFcont := continuousOn_of_kpWeightedChartJetProfiles L m P.place P.parameter P.entire
    hC inter_subset_left hne (fun i ν hν => hpos ν
      (fun a b hab => lt_of_le_of_lt (le_max_right _ _) (hν.2.2 a b hab)) i)
    B hB hBL hBz F hFM (fun ν j => P.coefficient ν g j) hEq
  exact (hFcont ν₀ ⟨mem_ball_self (by dsimp [R]; positivity), hν₀⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by dsimp [R]; positivity)))
      self_mem_nhdsWithin)

end Langlands.KazhdanPatterson
