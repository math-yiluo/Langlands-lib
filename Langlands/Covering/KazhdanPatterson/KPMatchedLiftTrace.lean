import Langlands.Covering.KazhdanPatterson.KPMatrixPowerTransfer
import Langlands.Covering.KazhdanPatterson.KPWeylFibreTransfer
import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegralProof
import Langlands.Covering.KazhdanPatterson.KPRegularLiftTrace
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.LeviClassSystem

/-! # Simultaneous trace transfer for arbitrary covering tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory JacquetLanglands BaseChange
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open NormalizedTwoCocycle.Extension (projection projection_inl inl projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

/-- The factor on the linear test when the pushforward of covering Haar
is `s` times the given linear Haar measure. -/
def kpMatchedTraceScale (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) (c : ℤ) (s : ℝ≥0) : ℂ :=
  (kpCharacterLiftConstant F r n c : ℂ)⁻¹ *
    (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * (s : ℂ)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
/-- Normalized orbital matching at every regular power, before scaling the
ordinary test for the Haar measures and character lift constant. -/
def KPStarOrbitalMatch (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (f : GeneralLinear r F → ℂ)
    (ft : (κ.pointwiseMul (determinantTwist H c)).Extension → ℂ) : Prop :=
  ∀ x : GeneralLinear r F, IsRegularSemisimple (x ^ n) →
    KPHeckeIntegralIdentity (κ.pointwiseMul (determinantTwist H c)) f ft x (kpTwistedStarMap hn κ H c x)

omit [CharZero F] [NeZero n] in
theorem KPStarOrbitalMatch.averaged [Fintype (rootsOfUnity n F)]
    {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {f : GeneralLinear r F → ℂ}
    {ft : (κ.pointwiseMul (determinantTwist H c)).Extension → ℂ}
    (hm : KPStarOrbitalMatch hn κ H c f ft)
    (ha : Distribution.IsAntiGenuine (inl (κ.pointwiseMul (determinantTwist H c))) ε.val ft) :
    PowerTransfer.AveragedMatch hn κ H c ε f ft := by
  have he : (fun y => (Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ *
      ∑ a, (ε.val a : ℂ) * ft (inl (κ.pointwiseMul (determinantTwist H c)) a * y)) = ft := by
    funext y
    have hterm (a) : (ε.val a : ℂ) * ft (inl (κ.pointwiseMul (determinantTwist H c)) a * y) =
        ft y := by rw [ha, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (ε.val a).ne_zero]
    simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _
  unfold PowerTransfer.AveragedMatch
  rw [he]
  exact hm

include hH hr hψ

set_option maxHeartbeats 3500000 in
/-- Every orbital match for the anti-genuine average yields the simultaneous
trace identity after multiplying the ordinary test by the transfer scalar. -/
theorem kpLiftTrace_of_averagedMatch [Fintype (rootsOfUnity n F)] (hr' : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (η : Measure (GeneralLinear r F)) [η.IsHaarMeasure],
    ∀ (s : ℝ≥0), ν.map (projection σ) = s • η →
    ∀ (ft : SchwartzBruhat σ.Extension) (f : SchwartzBruhat (GeneralLinear r F)),
      PowerTransfer.AveragedMatch hn κ H c ε f ft →
      ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        {τ : Representation ℂ σ.Extension V} {π : Representation ℂ (GeneralLinear r F) W},
        IsKPCharacterLift hn κ H c D ε τ π → ∀ (ht : IsAdmissible τ) (hπ : IsAdmissible π),
        Character.distribution ν τ ht ft = Character.distribution η π hπ (kpMatchedTraceScale F r n c s • f) := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro ν _ η _ s hs ft f hm
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  have : PolishSpace σ.Extension := QuotientIntegration.polishSpace_of_locallyCompact_group _
  let p := projection σ
  have hp : Continuous p := D.continuous_projection
  let μ := ν.map p
  change μ = s • η at hs
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_map ν p hp (projection_surjective σ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  intro Wt W _ _ _ _ τt τ lift ht h
  obtain ⟨θ, hθ, loc⟩ := characterLocalIntegrability F r τ h lift.2.2.1
  have val (x) (hx : IsRegularSemisimple x) : HasCharacterValue τ h x (θ x) :=
    hθ.hasCharacterValue (loc x hx)
  obtain ⟨Θ, hΘ, valt, -⟩ := kpCharacterLocalIntegrability F n hζ hn hA H hH
    r hr c hc ψ hψ D Wt τt ht lift.1
  have hf : Integrable (fun x => θ x * f x) μ := by
    simpa only [smul_eq_mul] using (hθ μ).1.integrable_smul_right_of_hasCompactSupport
      f.continuous f.hasCompactSupport
  have hft : Integrable (fun x => ft x * Θ x) ν := by
    simpa only [smul_eq_mul] using (hΘ ν).1.integrable_smul_left_of_hasCompactSupport
      (𝕜 := ℂ) ft.continuous ft.hasCompactSupport
  let d : ℂ := kpCharacterLiftConstant F r n c
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'
  have e : d * (∫ u, ft u * Θ u ∂ν) =
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * ∫ x, θ x * f x ∂μ := by
    refine PowerTransfer.integral_transfer hn κ H c ε kpWeylTorusPowerIntegral hp.measurable ν
      f θ ft Θ d hf hft hm ?_ ?_ ?_ ?_
    · intro t hreg u
      exact (val _ (isRegularSemisimple_conj hreg u)).unique ((val _ hreg).conjugate u)
    · intro δ hδ u z
      have hr : IsRegularSemisimple (projection σ (inl σ z * (u⁻¹ * δ * u))) := by
        rw [map_mul, projection_inl, one_mul, map_mul, map_mul, map_inv]
        exact isRegularSemisimple_conj hδ _
      exact (valt _ hr).unique (hasCharacterValue_mul_left_of_scalar
        ((valt _ hδ).conjugate u) (lift.2.1 z))
    · intro δ hδ hno
      apply hasCharacterValue_eq_zero_of_not_good ε lift.2.1 (valt δ hδ)
      intro hg
      have hmem : δ ∈ kpGoodRegularNonpowers σ := ⟨hδ, hg, by
        rintro ⟨x, hx⟩
        exact hno ⟨x, hx.symm⟩⟩
      rw [kpGoodRegularNonpowers_eq_empty hζ hH hr hψ kpGoodRegularSupport hr' h1] at hmem
      exact hmem
    · intro x hx
      obtain ⟨_, _, rel⟩ := lift.2.2.2
      obtain ⟨b, B, hb, hB, he⟩ := rel x hx
      have hr : IsRegularSemisimple (projection σ (kpTwistedStarMap hn κ H c x)) := by
        rw [projection_kpTwistedStarMap]; exact hx
      rw [(valt _ hr).unique hb, he, mul_inv_cancel_left₀ hd]
      apply finsum_congr
      intro t
      apply finsum_congr
      intro heq
      have hreg : IsRegularSemisimple (t ^ n) := heq.symm ▸ hx
      rw [(hB t heq).unique (val _ (kpRegular_of_regular_pow hreg))]
  have hscale : Character.distribution μ τ h f = (s : ℂ) * Character.distribution η τ h f := by
    rw [← distribution_smul_measure η τ h s f]
    congr 2
  have hprod : (∫ x, θ x * f x ∂μ) = Character.distribution μ τ h f := by
    rw [(hθ μ).2 f]
    simp only [mul_comm]
  rw [hprod, hscale] at e
  rw [(hΘ ν).2 ft, map_smul, smul_eq_mul, kpMatchedTraceScale, mul_assoc, mul_assoc,
    ← e, inv_mul_cancel_left₀ hd]

set_option maxHeartbeats 3500000 in
/-- The same ordinary test works for all local character lift pairs,
including when the covering test meets the singular locus. -/
theorem kpMatchedLiftTrace [Fintype (rootsOfUnity n F)] (hr' : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    haveI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    ∀ (ν : Measure σ.Extension) [ν.IsHaarMeasure] (η : Measure (GeneralLinear r F)) [η.IsHaarMeasure],
    ∀ ft : SchwartzBruhat σ.Extension, ∃ f : SchwartzBruhat (GeneralLinear r F),
      ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        {τ : Representation ℂ σ.Extension V} {π : Representation ℂ (GeneralLinear r F) W},
        IsKPCharacterLift hn κ H c D ε τ π → ∀ (ht : IsAdmissible τ) (hπ : IsAdmissible π),
        Character.distribution ν τ ht ft = Character.distribution η π hπ f := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  intro ν _ η _ ft
  have : Finite (projection σ).ker := finite_ker_projection σ hn
  have : SecondCountableTopology σ.Extension := D.secondCountableTopology (projection_surjective σ)
  let p := projection σ
  have hp : Continuous p := D.continuous_projection
  let μ := ν.map p
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_map ν p hp (projection_surjective σ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  let s := Measure.haarScalarFactor μ η
  have hs : μ = s • η := Measure.isMulLeftInvariant_eq_smul _ _
  obtain ⟨f, hf⟩ := kpMatrixPowerTransfer h1 hr ((mem_primitiveRoots (NeZero.pos n)).mp
    hζ.choose_spec) hn κ H D (antiGenuineProjection (inl σ) ε.val ft)
  have hm : PowerTransfer.AveragedMatch hn κ H c ε f ft := by
    have he : (antiGenuineProjection (inl σ) ε.val ft : σ.Extension → ℂ) =
        fun y => (Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ * ∑ a, (ε.val a : ℂ) * ft (inl σ a * y) :=
      funext (antiGenuineProjection_apply _ _ _)
    rw [he] at hf
    exact hf
  refine ⟨kpMatchedTraceScale F r n c s • f, ?_⟩
  exact kpLiftTrace_of_averagedMatch hζ hH hr hψ hr' h1 D ε ν η s hs ft f hm

end Langlands.KazhdanPatterson
