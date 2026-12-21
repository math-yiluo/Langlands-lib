import Langlands.Covering.KazhdanPatterson.KPMatchedLiftTrace
import Langlands.Covering.KazhdanPatterson.KPSmallCentralMatching

/-! # Trace transfer restricted by the determinant -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory JacquetLanglands BaseChange
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open NormalizedTwoCocycle.Extension (projection projection_inl inl projection_surjective)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)

/-- Keep the density above actual powers, including singular powers. -/
def kpPowerPart (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (Θ : σ.Extension → ℂ) (x : σ.Extension) : ℂ :=
  if ∃ y, projection σ x = y ^ n then Θ x else 0

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
private theorem powerPart_covariant (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (Θ : σ.Extension → ℂ) (x u : σ.Extension) (a : rootsOfUnity n F) (b : ℂ)
    (h : Θ (inl σ a * (u⁻¹ * x * u)) = b * Θ x) :
    kpPowerPart σ Θ (inl σ a * (u⁻¹ * x * u)) = b * kpPowerPart σ Θ x := by
  have eq : (∃ y, projection σ (inl σ a * (u⁻¹ * x * u)) = y ^ n) ↔
      ∃ y, projection σ x = y ^ n := by
    rw [map_mul, projection_inl, one_mul, map_mul, map_mul, map_inv]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨MulAut.conj (projection σ u) y, ?_⟩
      rw [← map_pow, ← hy, MulAut.conj_apply, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
    · rintro ⟨y, hy⟩
      refine ⟨MulAut.conj (projection σ u)⁻¹ y, ?_⟩
      rw [← map_pow, ← hy, MulAut.conj_apply, inv_inv]
  unfold kpPowerPart
  simp only [eq, h, mul_ite, mul_zero]

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
include hH hr hψ
set_option maxHeartbeats 3500000 in
/-- A normalized match transfers traces if the covering test vanishes on
all good regular nonpowers. -/
theorem kpLiftTrace_of_powerMatch [Fintype (rootsOfUnity n F)] :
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
      (∀ y ∈ kpGoodRegularNonpowers σ, ft y = 0) →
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
  intro ν _ η _ s hs ft f hm haway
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
  have hsame : (fun x => ft x * Θ x) =ᵐ[ν] (fun x => ft x * kpPowerPart σ Θ x) := by
    filter_upwards [ae_regularSemisimple_projection σ D hn ν] with x hx
    by_cases hpw : ∃ y, projection σ x = y ^ n
    · rw [kpPowerPart, ite_eq_left hpw]
    rw [kpPowerPart, ite_eq_right hpw, mul_zero]
    by_cases hg : IsGoodCoverElement (projection σ) x
    · rw [haway x ⟨hx,hg,hpw⟩, zero_mul]
    rw [hasCharacterValue_eq_zero_of_not_good ε lift.2.1 (valt x hx) hg, mul_zero]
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
    rw [integral_congr_ae hsame]
    refine PowerTransfer.integral_transfer hn κ H c ε kpWeylTorusPowerIntegral hp.measurable ν
      f θ ft (kpPowerPart σ Θ) d hf (hft.congr hsame) hm ?_ ?_ ?_ ?_
    · intro t hreg u
      exact (val _ (isRegularSemisimple_conj hreg u)).unique ((val _ hreg).conjugate u)
    · intro δ hδ u z
      have hr : IsRegularSemisimple (projection σ (inl σ z * (u⁻¹ * δ * u))) := by
        rw [map_mul, projection_inl, one_mul, map_mul, map_mul, map_inv]
        exact isRegularSemisimple_conj hδ _
      apply powerPart_covariant
      exact (valt _ hr).unique (hasCharacterValue_mul_left_of_scalar
        ((valt _ hδ).conjugate u) (lift.2.1 z))
    · intro δ hδ hno
      exact ite_eq_right (by rintro ⟨x,hx⟩; exact hno ⟨x,hx.symm⟩)
    · intro x hx
      obtain ⟨_, _, rel⟩ := lift.2.2.2
      obtain ⟨b, B, hb, hB, he⟩ := rel x hx
      have hr : IsRegularSemisimple (projection σ (kpTwistedStarMap hn κ H c x)) := by
        rw [projection_kpTwistedStarMap]; exact hx
      rw [kpPowerPart, ite_eq_left ⟨x, projection_kpTwistedStarMap hn κ H c x⟩]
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

/-- Within the determinant power subgroup a good regular element lies
above an actual power. This uses the description of the covered centre. -/
theorem kpGoodRegularNonpowers.disjoint_det :
    let σ := (K).pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    Disjoint (kpGoodRegularNonpowers σ) (determinantPowerPreimage σ n : Set σ.Extension) := by
  intro σ hdiag
  apply Set.disjoint_left.mpr
  rintro y ⟨hreg, hg, hnop⟩ hy
  obtain ⟨z,x,he,_⟩ := kpGoodRegularSupport F n hζ hn hA H hH r hr c hc ψ hψ y hreg hg
  have hx : x ^ n ∈ determinantPowerSubgroup n r F := by
    rw [mem_determinantPowerSubgroup, map_pow]
    exact ⟨_,rfl⟩
  change projection σ y ∈ determinantPowerSubgroup n r F at hy
  rw [he] at hy
  obtain ⟨a,b,ha,hb⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hdiag hr
    (hilbertNormResiduePairing_skew hζ hH) hn hA (hilbertNormResiduePairing_radical hζ hH)
    z.property ((determinantPowerSubgroup n r F).mul_mem_cancel_right hx |>.mp hy)
  have hcomm : Commute (scalar b) x := Matrix.GeneralLinearGroup.scalar_commute b x
  apply hnop
  exact ⟨scalar b * x, he.trans (by rw [hcomm.mul_pow, ← map_pow, hb]; exact congrArg (· * x ^ n) ha)⟩

end Langlands.KazhdanPatterson
