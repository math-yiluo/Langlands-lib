import Langlands.Analysis.SeveralComplex.Hartogs.Osgood
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatEvaluation
import Langlands.Covering.KazhdanPatterson.KPEisensteinHeightShiftLinear
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueFiniteEquivariance

/-!
# Right translation of normalized flat intertwining values

The right translate of a flat value can be untwisted to a section of the original
induction. Along a complex line in the real generic direction the untwisted
translates are parametrized by the factorial powers in `ℓ¹`.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric NumberField
open scoped NNReal _root_.Topology

namespace Langlands.Analysis.HolomorphicFamily

open SeveralComplex

/-- Local seminorm bounds and separate holomorphy allow a section vector to
vary holomorphically with the parameter. -/
theorem differentiableOn_apply_of_hasLocalSeminormBound
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z : Set P} (hZ : IsOpen Z) {L : P → X →ₗ[ℂ] ℂ}
    (hL : ∀ z ∈ Z, HasLocalSeminormBound L z)
    (hhol : ∀ x, DifferentiableOn ℂ (fun z => L z x) Z)
    {v : P → X} (hv : DifferentiableOn ℂ v Z) :
    DifferentiableOn ℂ (fun z => L z (v z)) Z := by
  have hcont (z : P) (hz : z ∈ Z) : Continuous (L z) := by
    obtain ⟨δ, hδ, p, hp, hpL⟩ := hL z hz
    apply continuous_of_continuousAt_zero (L z)
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hlim := hp.continuousAt (x := (0 : X))
    rw [ContinuousAt, map_zero] at hlim
    exact squeeze_zero (fun x => norm_nonneg (L z x)) (hpL z (mem_ball_self hδ)) hlim
  have hprod : DifferentiableOn ℂ (fun z : P × P => L z.1 (v z.2)) (Z ×ˢ Z) := by
    apply differentiableOn_prod_of_locallyBounded hZ hZ (fun y _ => hhol (v y))
    · intro z hz
      exact (⟨L z, hcont z hz⟩ : X →L[ℂ] ℂ).differentiable.comp_differentiableOn hv
    · rintro ⟨z, y⟩ ⟨hz, hy⟩
      obtain ⟨δ, hδ, p, hp, hpL⟩ := hL z hz
      refine ⟨p (v y) + 1, ?_⟩
      have hball := (continuous_fst.tendsto (z, y)).eventually (ball_mem_nhds z hδ)
      have hvy : ContinuousAt v y :=
        (hv y hy).continuousWithinAt.continuousAt (hZ.mem_nhds hy)
      have hpy : ContinuousAt (fun y' => p (v y')) y := hp.continuousAt.comp hvy
      have hc : ContinuousAt (fun q : P × P => p (v q.2)) (z, y) :=
        hpy.comp (f := Prod.snd) (x := (z, y)) continuous_snd.continuousAt
      have hb := hc.eventually_lt continuousAt_const (lt_add_one (p (v y)))
      filter_upwards [hball, hb] with q hq hq'
      exact (hpL q.1 hq _).trans hq'.le
  exact hprod.comp (differentiable_id.prodMk differentiable_id).differentiableOn
    (fun z hz => show (z, z) ∈ Z ×ˢ Z from ⟨hz, hz⟩)

end Langlands.Analysis.HolomorphicFamily

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]

/-- Right translation at a flat parameter, transported to the untwisted functions. -/
def flatBorelRightTranslate (p : E →* AdelicGL K r) (ν : Fin r → ℂ) (h : E) (f : E → ℂ) :
    E → ℂ :=
  flatBorelFamily p (fun x => flatBorelFamily p f ν (x * h)) (-ν)

theorem flatBorelFamily_flatBorelRightTranslate (p : E →* AdelicGL K r) (ν : Fin r → ℂ)
    (h : E) (f : E → ℂ) :
    flatBorelFamily p (flatBorelRightTranslate p ν h f) ν = fun x =>
      flatBorelFamily p f ν (x * h) := by
  funext x
  rw [flatBorelRightTranslate, flatBorelFamily]
  exact (eq_borelHeightCharacter_mul_flatBorelFamily_neg _ ν
    (exists_isBorelIwasawaDiagonal (p x)).choose_spec).symm

private def heightShiftProfile (ν : Fin r → ℂ) (x : Fin r → ℝ) : ℂ :=
  Complex.exp (∑ j, (x j : ℂ) * ν j)

private theorem contDiff_heightShiftProfile (ν : Fin r → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (heightShiftProfile ν) :=
  (ContDiff.sum fun j _ =>
    (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin r => ℝ) j)).mul
      contDiff_const).cexp

private theorem flatBorelRightTranslate_eq_heightShiftProfile (p : E →* AdelicGL K r)
    (ν : Fin r → ℂ) (h : E) (f : E → ℂ) (x : E) :
    flatBorelRightTranslate p ν h f x =
      heightShiftProfile ν (iwasawaHeightIncrement (p h) (p x)) * f (x * h) := by
  simp only [flatBorelRightTranslate, flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul,
    borelIwasawaHeightCharacter, Pi.neg_apply, heightShiftProfile, iwasawaHeightIncrement]
  rw [← mul_assoc, ← Complex.exp_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.HolomorphicFamily Langlands.Analysis.SeveralComplex
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open NormalizedIntertwiningOperator NormalizedConstantTerm
open NormalizedTwoCocycle.Extension (projection)
open _root_.MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ}
  {l : Fin r → ℝ} {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "L1" => lp (fun _ : ℕ => ℂ) 1

private abbrev translationStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

theorem flatBorelRightTranslate_mem_kpEisensteinSections {f : E → ℂ} (hf : f ∈ S ω)
    (ν : V) (h : E) : flatBorelRightTranslate P ν h f ∈ S ω := by
  simp only [show flatBorelRightTranslate P ν h f = fun x =>
    heightShiftProfile ν (iwasawaHeightIncrement (P h) (P x)) * f (x * h) from
      funext (flatBorelRightTranslate_eq_heightShiftProfile P ν h f)]
  exact iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ
    (rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hf h)
    (contDiff_heightShiftProfile ν) (P h)

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem flatBorelRightTranslate_genericLine (ν : V) (t : ℂ) (h x : E) (f : E → ℂ) :
    flatBorelRightTranslate P (ν + t • genericDirection r) h f x =
      Complex.exp ((iwasawaHeightShift (fun j => (j.val : ℝ)) (P h) (P x) : ℂ) * t) *
        flatBorelRightTranslate P ν h f x := by
  simp only [flatBorelRightTranslate_eq_heightShiftProfile, heightShiftProfile, iwasawaHeightShift,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, genericDirection]
  rw [← mul_assoc, ← Complex.exp_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    change (iwasawaHeightIncrement (P h) (P x) j : ℂ) * (ν j + t * (j.val : ℂ)) =
      (j.val : ℂ) * (iwasawaHeightIncrement (P h) (P x) j : ℂ) * t +
        (iwasawaHeightIncrement (P h) (P x) j : ℂ) * ν j
    ring

private theorem exists_dominant_on_genericLine (l : Fin r → ℝ) (ν : V) :
    ∃ t : ℂ, IsKPEisensteinDominant (fun j => l j + ((ν + t • genericDirection r) j).re) := by
  let a (j : Fin r) := l j + (ν j).re
  obtain ⟨B, hB⟩ := (Set.finite_range (fun ij : Fin r × Fin r => a ij.2 - a ij.1)).bddAbove
  refine ⟨((-(B + 2) : ℝ) : ℂ), ?_⟩
  intro i j hij
  have hBij : a j - a i ≤ B := hB ⟨(i, j), rfl⟩
  have hij' : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hij
  simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, genericDirection,
    Complex.natCast_re]
  dsimp only [a] at hBij
  rw [hij']
  nlinarith

private theorem exists_dominant_regular_on_genericLine
    (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j)) (ν : V) :
    ∃ t : ℂ, IsKPEisensteinDominant (fun j => l j + ((ν + t • genericDirection r) j).re) ∧
      IsKPIntertwiningNormalizationRegular n Λ (ν + t • genericDirection r) := by
  obtain ⟨x, hx⟩ := exists_dominant_on_genericLine l ν
  let b := ν + x • genericDirection r
  have htend : Tendsto (fun u : ℂ => b + u • genericDirection r) (𝓝[≠] 0) (𝓝 b) := by
    have hc : Continuous (fun u : ℂ => b + u • genericDirection r) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht : Tendsto (fun u : ℂ => b + u • genericDirection r) (𝓝 0)
        (𝓝 (b + (0 : ℂ) • genericDirection r)) := hc.tendsto 0
    rw [zero_smul, add_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hdom := htend.eventually (eventually_dominant hx)
  have hreg : ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      IsKPIntertwiningNormalizationRegular n Λ (b + u • genericDirection r) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · exact (eventually_root_line n (i, j) b (genericDirection r)
        (genericDirection_sub_ne_zero n (NeZero.ne n) hij) 1
        (hΛ i j hij).1 (hΛ i j hij).not_eventually_eq_zero).mono fun _ h _ => h
  obtain ⟨u, hdu, hru⟩ := (hdom.and hreg).exists
  exact ⟨x + u, by simpa only [add_smul, ← add_assoc, b] using And.intro hdu hru⟩

variable [Finite A]
  (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hN hμ hω hl hχ hχinv hΛ in
/-- On the normalization strip, the operator at a flat value commutes with
right translation of that value. -/
theorem IsKPNormalizedIntertwiningFamily.flatValue_rightTranslation
    {f : E → ℂ} (hf : f ∈ S ω) (w : Equiv.Perm (Fin r)) (g h : E)
    {ν : V} (hν : ν ∈ translationStrip n l) :
    N w (fun x => flatBorelFamily P f ν (x * h)) g =
      N w (flatBorelFamily P f ν) (g * h) := by
  let line (t : ℂ) := ν + t • genericDirection r
  have hline : Differentiable ℂ line :=
    (differentiable_id.smul_const (genericDirection r)).const_add ν
  let Z := line ⁻¹' translationStrip n l
  have hZ : IsOpen Z := (isOpen_strip n l).preimage hline.continuous
  have hconv : Convex ℝ Z := by
    let m : ℂ →ₗ[ℝ] V :=
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (genericDirection r)).restrictScalars ℝ
    exact ((convex_strip n l).translate_preimage_right ν).linear_preimage m
  have hzero : (0 : ℂ) ∈ Z := by simpa [Z, line] using hν
  let f₀ := flatBorelRightTranslate P ν h f
  have hf₀ : f₀ ∈ S ω := flatBorelRightTranslate_mem_kpEisensteinSections hf ν h
  obtain ⟨C, _, J, hJ, hbound, hJexp⟩ :=
    exists_kpEisensteinHeightShiftLinear D c hOpen hπ hA σ hσ hf₀
      (fun j => (j.val : ℝ)) (P h)
  let J₀ : L1 →ₗ[ℂ] S ω := J.codRestrict _ hJ
  have hJcont (x : E) : Continuous fun q => (J₀ q).val x := by
    let M : L1 →ₗ[ℂ] ℂ := (LinearMap.proj x).comp J
    change Continuous M
    exact (M.mkContinuous (C * ‖f₀ x‖) fun q => by
      rw [mul_right_comm]
      exact hbound q x).continuous
  obtain ⟨q, hq, hqexp⟩ := exists_differentiable_lp_one_factorialPowers
  have hsection (t : ℂ) : (J₀ (q t)).val = flatBorelRightTranslate P (line t) h f := by
    funext x
    change J (q t) x = _
    rw [hJexp, flatBorelRightTranslate_genericLine]
    simp_rw [hqexp]
    rw [tsum_factorialWeighted_factorialPowers]
  let L (t : ℂ) := (hN.flatValueEval hμ hω hl hχ hχinv hΛ w g (line t)).comp J₀
  have hLoc (t : ℂ) (ht : t ∈ Z) : HasLocalSeminormBound L t := by
    obtain ⟨δ, hδ, p, hp, hpL⟩ :=
      hN.hasLocalSeminormBound_flatValue hμ hω hl hχ hχinv hΛ J₀ hJcont w g ht
    obtain ⟨τ, hτ, hsub⟩ := Metric.mem_nhds_iff.1
      (hline.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (line t) hδ))
    exact ⟨τ, hτ, p, hp, fun s hs x => hpL (line s) (hsub hs) x⟩
  have hhol (x : L1) : DifferentiableOn ℂ (fun t => L t x) Z := by
    refine ((hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w (J₀ x).2
      (isFlatBorelFamily_flatBorelFamily P (J₀ x).val) g).comp hline.differentiableOn
      (mapsTo_preimage line _)).congr fun t ht => ?_
    exact hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g ht (J₀ x)
  let H (t : ℂ) := L t (q t)
  let H' (t : ℂ) := N w (flatBorelFamily P f (line t)) (g * h)
  have hH : DifferentiableOn ℂ H Z :=
    differentiableOn_apply_of_hasLocalSeminormBound hZ hLoc hhol hq.differentiableOn
  have hH' : DifferentiableOn ℂ H' Z :=
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f) (g * h)).comp hline.differentiableOn
      (mapsTo_preimage line _)
  have heval (t : ℂ) (ht : t ∈ Z) : H t =
      N w (fun x => flatBorelFamily P f (line t) (x * h)) g := by
    change hN.flatValueEval hμ hω hl hχ hχinv hΛ w g (line t) (J₀ (q t)) = _
    rw [hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g ht, hsection,
      flatBorelFamily_flatBorelRightTranslate]
  have heq (t : ℂ) (ht : IsKPEisensteinDominant (fun j => l j + (line t j).re))
      (hr : IsKPIntertwiningNormalizationRegular n Λ (line t)) : H t = H' t := by
    let := D.adelicTopology
    change hN.flatValueEval hμ hω hl hχ hχinv hΛ w g (line t) (J₀ (q t)) = _
    rw [hN.flatValueEval_apply hμ hω hl hχ hχinv hΛ w g (mem_strip_of_dominant n ht)]
    rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w (J₀ (q t)).2
      (isFlatBorelFamily_flatBorelFamily P _) ht hr g, hsection,
      flatBorelFamily_flatBorelRightTranslate, borelIntertwiningIntegral_comp_right]
    exact (hN.eq_factor_mul_integral hω hl hχ hχinv hΛ w hf
      (isFlatBorelFamily_flatBorelFamily P f) ht hr (g * h)).symm
  obtain ⟨t₀, ht₀, ht₁⟩ := exists_dominant_regular_on_genericLine (n := n) (l := l) hΛ ν
  have hgerm : ∀ᶠ t in 𝓝 t₀, H t - H' t = 0 := by
    filter_upwards [hline.continuous.continuousAt.preimage_mem_nhds (eventually_dominant ht₀),
      hline.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_kpIntertwiningNormalizationRegular n Λ).mem_nhds ht₁)] with t ht hd
    exact sub_eq_zero.mpr (heq t ht hd)
  have hall := (analyticOnNhd_of_differentiableOn hZ (hH.sub hH')).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected (mem_strip_of_dominant n ht₀) hgerm
  have h0 := sub_eq_zero.mp (hall hzero)
  rw [heval 0 hzero] at h0
  simpa only [H', line, zero_smul, add_zero] using h0

end Langlands.KazhdanPatterson
