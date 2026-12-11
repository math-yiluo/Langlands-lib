import Langlands.Geometry.Manifold.LinearLieGroup.NormalizedExponentialDensity
import Langlands.Shimura.PEL.HarrisShelstadRankOneProductBox
import Langlands.Shimura.PEL.HarrisShelstadRankOneQuotientMeasure
import Langlands.Shimura.PEL.HarrisShelstadRankOneTransverseFiberVolume

/-! Comparison of the trace-normalized quotient measure with the discriminant fiber measure. -/

noncomputable section

open Filter Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory Metric Set
open scoped ENNReal Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Fin 2 → ℝ
local notation "U" r:max => signatureUnitary 2 r

private theorem tendsto_prodExp_of_exponentialDensity {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
    [MeasurableSpace G] [borelG : BorelSpace G] (h : IsExpLieAlgebra G 𝔤)
    (μ : Measure G) [haarG : μ.IsHaarMeasure] {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤)
    {β : LinearMap.BilinForm ℝ 𝔤} (hμ : h.HasExponentialDensity μ β 1) :
    Tendsto (fun a : ℝ => μ.real (h.prodExp (⇑b) '' ball 0 a) / (2 * a) ^ d)
      (𝓝[>] 0) (𝓝 (Real.sqrt |(LinearMap.BilinForm.toMatrix b β).det|)) := by
  apply h.tendsto_prodExp_volume_of_tendsto_exp μ b
  simpa only [one_mul, IsExpLieAlgebra.exponentialBox] using hμ.tendsto_basis h b

private theorem rankOneTraceGram_eq {𝔤 : Submodule ℝ Mat} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔤) :
    LinearMap.BilinForm.toMatrix b (rankOneRealTraceForm.restrict 𝔤) =
      rankOneTraceGram (fun i => (b i : Mat)) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, rankOneTraceGram, Matrix.of_apply]
  rfl

variable {r : ℕ} {x ρ : ℝ}

local notation "p" => (x, (ρ : ℂ))
local notation "H" => rankOneCentralizer r p
local notation "HM" => rankOneMatrixCentralizer r p
local notation "Q" => LeftQuotient H
local notation "s" => rankOneQuadraticForm (rankOneSignatureSign r) p

variable [mU : MeasurableSpace (signatureUnitary 2 r)] [bU : BorelSpace (signatureUnitary 2 r)]
  [mH : MeasurableSpace (rankOneCentralizer r (x, (ρ : ℂ)))]
  [bH' : BorelSpace (rankOneCentralizer r (x, (ρ : ℂ)))]
  [mM : MeasurableSpace (rankOneMatrixCentralizer r (x, (ρ : ℂ)))]
  [bM : BorelSpace (rankOneMatrixCentralizer r (x, (ρ : ℂ)))]
  [mQ : MeasurableSpace (LeftQuotient (rankOneCentralizer r (x, (ρ : ℂ))))]
  [bQ : BorelSpace (LeftQuotient (rankOneCentralizer r (x, (ρ : ℂ))))]

/-- The trace-normalized quotient measure is the invariant fiber measure divided by the
square root of the absolute discriminant. -/
def HarrisShelstadRankOneQuotientNormalizationStatement (μG : Measure (U r)) [μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular] (ν : Measure Q)
    (hc : IsClosed (rankOneOrbit r p)) : Prop :=
  have := bQ;
  have := bM;
  have := bU;
  ∀ (_ : 0 < ρ) (_ : s ≠ 0)
    (_ : (rankOneUnitaryExp r).HasExponentialDensity μG
      (rankOneRealTraceForm.restrict (rankOneUnitaryLie r)) 1)
    (_ : (rankOneCentralizerExp r x ρ).HasExponentialDensity (μH.map (rankOneCentralizerMatrixEquiv r p))
      (rankOneRealTraceForm.restrict (rankOneCentralizerLie r x ρ)) 1)
    (_ : IsCompatible H μG μH ν),
  ν = ENNReal.ofReal ((Real.sqrt |s|)⁻¹) • rankOneQuotientFiberMeasure hc

include bU bM in
set_option maxHeartbeats 800000 in
theorem harrisShelstadRankOneQuotientNormalization (μG : Measure (U r)) [haarU : μG.IsHaarMeasure]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] [μH.Regular]
    (ν : Measure Q) (hc : IsClosed (rankOneOrbit r p)) :
    HarrisShelstadRankOneQuotientNormalizationStatement μG μH ν hc := by
  intro hρ hs hG hH hν
  let e := rankOneCentralizerMatrixEquiv r p
  let μM := μH.map e
  let haarM : μM.IsHaarMeasure := e.isHaarMeasure_map μH
  let _ : ν.Regular := hν.regular
  let _ : LocallyCompactSpace (U r) := (rankOneUnitaryExp r).locallyCompactSpace
  let _ : SecondCountableTopology (U r) := secondCountableTopology_subgroup (U r)
  let bG := rankOneUnitaryLieBasis r x ρ hρ.ne'
  let bH := rankOneCentralizerLieBasis r x ρ hρ.ne'
  let EG := (rankOneUnitaryExp r).prodExp (⇑bG)
  let EM := (rankOneCentralizerExp r x ρ).prodExp (⇑bH)
  let A (a : ℝ) := rankOneStabilizerExp r x ρ hρ.ne' '' ball (0 : T) a
  let B (a : ℝ) := EG '' ball 0 a
  let S (a : ℝ) := rankOneTransverseExp r x ρ hρ.ne' '' ball (0 : T) a
  let D (a : ℝ) := leftQuotientMap H '' S a
  let P := rankOneTransverseOrbit r x ρ hρ.ne'
  let μF := rankOneFiberMeasure (rankOneSignatureSign r) s
  let νF := rankOneQuotientFiberMeasure hc
  have hGramG : (fun i => (bG i : Mat)) = rankOneLieDirections r x ρ :=
    funext (harrisShelstadRankOneLieBases r x ρ hρ.ne').1
  have hGramH : (fun i => (bH i : Mat)) = rankOneCentralizerDirections r x ρ :=
    funext (harrisShelstadRankOneLieBases r x ρ hρ.ne').2
  obtain ⟨hDG, hDH⟩ := harrisShelstadRankOneTraceGram r x ρ hρ
  have hlimG : Tendsto (fun a => μG.real (B a) / (2 * a) ^ 4) (𝓝[>] 0) (𝓝 (4 * ρ)) := by
    have hl := tendsto_prodExp_of_exponentialDensity (borelG := bU) (haarG := haarU)
      (rankOneUnitaryExp r) μG bG hG
    rwa [rankOneTraceGram_eq, hGramG, hDG] at hl
  have hAmass (a : ℝ) : μH.real (A a) = μM.real (EM '' ball 0 a) := by
    simp only [μM, measureReal_def]
    rw [show (μH.map e) (EM '' ball 0 a) = μH (e ⁻¹' (EM '' ball 0 a)) from
      e.toHomeomorph.toMeasurableEquiv.map_apply _]
    have heq : e.symm '' (EM '' ball 0 a) = e ⁻¹' (EM '' ball 0 a) :=
      e.toHomeomorph.toEquiv.symm.image_eq_preimage_symm _
    rw [show A a = (e.symm ∘ EM) '' ball 0 a from rfl, image_comp, heq]
  have hlimH : Tendsto (fun a => μH.real (A a) / (2 * a) ^ 2)
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt |s|)) := by
    have hl := tendsto_prodExp_of_exponentialDensity (borelG := bM) (haarG := haarM)
      (rankOneCentralizerExp r x ρ) μM bH hH
    rw [rankOneTraceGram_eq, hGramH, hDH] at hl
    simpa only [hAmass] using hl
  obtain ⟨⟨δ, hδ, hI⟩, hlimF⟩ := harrisShelstadRankOneTransverseFiberVolume r x ρ hρ
  have hOrbitImage (a : ℝ) : rankOneOrbitMap hc '' D a = P '' ball 0 a := by
    change rankOneOrbitMap hc '' (leftQuotientMap H '' (rankOneTransverseExp r x ρ hρ.ne' '' _)) = _
    rw [← image_comp, ← image_comp]
    rfl
  have hDmass (a : ℝ) : νF.real (D a) = μF.real (P '' ball 0 a) := by
    rw [measureReal_def, measureReal_def]
    change (rankOneQuotientFiberMeasure hc (D a)).toReal = _
    rw [rankOneQuotientFiberMeasure_apply, hOrbitImage]
  have hlimDF : Tendsto (fun a => νF.real (D a) / (2 * a) ^ 2) (𝓝[>] 0) (𝓝 (2 * ρ)) := by
    simp_rw [hDmass]
    exact hlimF
  have hmass : μF (rankOneOrbit r p) ≠ 0 := by
    intro hzero
    have hνF : νF = 0 := Measure.measure_univ_eq_zero.mp (by
      change rankOneQuotientFiberMeasure hc univ = 0
      rw [rankOneQuotientFiberMeasure_univ]
      exact hzero)
    rw [hνF] at hlimDF
    simp only [measureReal_zero_apply, zero_div] at hlimDF
    have he := tendsto_nhds_unique hlimDF (tendsto_const_nhds (x := (0 : ℝ)))
    linarith
  obtain ⟨C, hC, hscale⟩ := exists_pos_smul_eq_rankOneQuotientFiberMeasure hc μH ν
    hν.nonzero hν.right_invariant hmass
  have hlimD : Tendsto (fun a => ν.real (D a) / (2 * a) ^ 2) (𝓝[>] 0) (𝓝 (C * (2 * ρ))) := by
    rw [hscale]
    simpa only [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hC.le, mul_div_assoc] using
      (tendsto_const_nhds (x := C)).mul hlimDF
  obtain ⟨aG, _, haG, _, _, hOpenG⟩ :=
    @IsExpLieAlgebra.exists_prodExp_measure_real Mat _ _ _ _ _ _ (rankOneUnitaryExp r)
      mU bU μG haarU 4 bG
  obtain ⟨aM, _, haM, _, _, hOpenM⟩ :=
    @IsExpLieAlgebra.exists_prodExp_measure_real Mat _ _ _ _ _ _ (rankOneCentralizerExp r x ρ)
      mM bM μM haarM 2 bH
  have hlim : Tendsto (fun a => μG.real (B a) / (2 * a) ^ 4) (𝓝[>] 0)
      (𝓝 ((2 * Real.sqrt |s|) * (C * (2 * ρ)))) := by
    refine (hlimH.mul hlimD).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (lt_min haG haM))] with a ha
    obtain ⟨haδ, haGM⟩ := lt_min_iff.mp ha.2
    obtain ⟨hag, ham⟩ := lt_min_iff.mp haGM
    have hA : IsOpen (A a) := by
      change IsOpen ((e.symm ∘ EM) '' ball 0 a)
      rw [image_comp]
      exact e.symm.toHomeomorph.isOpenMap _ (hOpenM _ isOpen_ball (ball_subset_ball ham.le)).1
    have hB : IsOpen (B a) := (hOpenG _ isOpen_ball (ball_subset_ball hag.le)).1
    have hbox : B a = quotientLocalProduct H (A a) (S a) :=
      harrisShelstadRankOneProductBox r x ρ hρ.ne' a ha.1
    have hquot : leftQuotientMap H '' B a = D a := by
      rw [hbox]
      ext q
      constructor
      · rintro ⟨_, ⟨⟨k, g⟩, ⟨_, hg⟩, rfl⟩, rfl⟩
        exact ⟨g, hg, (leftQuotientMap_subgroup_mul H k g).symm⟩
      · rintro ⟨g, hg, rfl⟩
        let k := rankOneStabilizerExp r x ρ hρ.ne' 0
        exact ⟨k.val * g, ⟨(k, g), ⟨mem_image_of_mem _ (mem_ball_self ha.1), hg⟩, rfl⟩,
          leftQuotientMap_subgroup_mul H k g⟩
    have hDopen : IsOpen (D a) := hquot ▸ (leftQuotient_isOpenQuotientMap H).isOpenMap _ hB
    have hSinj : InjOn (leftQuotientMap H) (S a) := by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ h
      have he : P t = P u := congrArg (rankOneOrbitMap hc) h
      rw [hI (ball_subset_ball haδ.le ht) (ball_subset_ball haδ.le hu) he]
    have hvol := quotientLocalProductVolume H μG μH ν (isClosed_rankOneCentralizer r p)
      hν (A a) (S a) hSinj hA.measurableSet (hbox ▸ hB.measurableSet) hDopen.measurableSet
    have hreal := congrArg ENNReal.toReal hvol
    rw [ENNReal.toReal_mul, ← hbox] at hreal
    change μG.real (B a) = μH.real (A a) * ν.real (D a) at hreal
    change μH.real (A a) / (2 * a) ^ 2 * (ν.real (D a) / (2 * a) ^ 2) = μG.real (B a) / (2 * a) ^ 4
    rw [div_mul_div_comm, ← pow_add, ← hreal]
  have hcoeff := tendsto_nhds_unique hlim hlimG
  have hmul : C * Real.sqrt |s| = 1 := by
    apply mul_right_cancel₀ (show 4 * ρ ≠ 0 by positivity)
    calc
      C * Real.sqrt |s| * (4 * ρ) = (2 * Real.sqrt |s|) * (C * (2 * ρ)) := by ring
      _ = 1 * (4 * ρ) := by rw [hcoeff, one_mul]
  have hCs : C = (Real.sqrt |s|)⁻¹ := by
    have hne := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
    calc
      C = (C * Real.sqrt |s|) / Real.sqrt |s| := (mul_div_cancel_right₀ _ hne).symm
      _ = (Real.sqrt |s|)⁻¹ := by rw [hmul, one_div]
  rw [hscale, hCs]

end Langlands.Shimura.KottwitzReal
