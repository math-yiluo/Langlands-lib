import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCentreMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceSectionExpansion

/-! # Central matching on the determinant-power part -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory GeneralLinear ValuativeRel LocalField KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap projection_inl)
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis Filter _root_.Topology
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The averaging argument of `kpCentralMatching_of_orbital` with an explicit
hypothesis on the restriction of the given Haar measure. -/
private theorem matching_of_restriction :
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ hσ : (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u),
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∀ (ν : Measure (Subgroup.center σ.Extension)) [ν.IsHaarMeasure],
    letI : TopologicalSpace (rootsOfUnity n F) := ⊥
    letI : MeasurableSpace (rootsOfUnity n F) := borel _
    let β := coefficientScalarPower σ H c (fun a : rootsOfUnity n F => show a ^ n = 1 from Subtype.ext a.property) hσ
    ν.restrict (β.range : Set (Subgroup.center σ.Extension)) = (Measure.count.prod μ).map β →
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
        (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat σ.Extension),
        (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        KPStarOrbitalMatch hn κ H c f (fun y => ∑ a, ft (inl σ a * y) * (ε.val a : ℂ)) →
        ∀ (ω : Fˣ →* ℂˣ), IsOpen (ω.ker : Set Fˣ) →
          AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft := by
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH σ hσ D
  let := D.topology
  intro _ _ _ _ μ _ ν _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : TopologicalSpace (rootsOfUnity n F) := ⊥
  have : DiscreteTopology (rootsOfUnity n F) := ⟨rfl⟩
  let : MeasurableSpace (rootsOfUnity n F) := borel _
  have : BorelSpace (rootsOfUnity n F) := ⟨rfl⟩
  have : SecondCountableTopology F := HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have := LocalFieldTopology.units_locallyCompactSpace F
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  intro β hres
  have hμ (φ : Subgroup.center σ.Extension → ℂ) (hφ : Continuous φ) (hk : HasCompactSupport φ)
      (hz : ∀ z, z ∉ β.range → φ z = 0) : (∫ z, φ z ∂ν) = ∫ u, ∑ a, φ (β (a,u)) ∂μ := by
    have hi : Integrable φ ((Measure.count.prod μ).map β) := by
      rw [← hres]
      exact (hφ.integrable_of_hasCompactSupport hk).restrict
    have hb : Measurable β := (show Continuous β from (kpCoefficientScalarTopology hr hn σ H c hA hσ D).1).measurable
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, hres,
      integral_map hb.aemeasurable hφ.aestronglyMeasurable,
      integral_prod_symm (fun x => φ (β x)) (hi.comp_measurable hb)]
    simp only [integral_count]
  intro ε f ft hs hm
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  have hnz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let b := antiGenuineProjection (inl σ) ε.val ft
  let ψ := N • b
  have he (y : σ.Extension) : ψ y = ∑ a, ft (inl σ a * y) * (ε.val a : ℂ) := by
    change N * antiGenuineProjection (inl σ) ε.val ft y = _
    rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ hnz]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h : KPStarOrbitalMatch hn κ H c f ψ := by
    rw [show ⇑ψ = _ from funext he]
    exact hm
  intro ω hω η hε hη
  have hc := ft.continuous
  have hk := ft.hasCompactSupport
  have hsk := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  have ho := isOpen_ker_of_scalarPowerLift_compatibility σ hA (ωt := η)
    (fun z => hη z _) D hr hn hω
  have hcont := continuous_of_isOpen_ker_units η ho
  apply kpStarOrbitalAverage hr hn κ H c D μ ω (continuous_of_isOpen_ker_units ω hω) f ψ _
    f.continuous f.hasCompactSupport ψ.continuous ψ.hasCompactSupport h
  intro x hx
  let X := kpTwistedStarMap hn κ H c x
  let φ : Subgroup.center σ.Extension → ℂ := fun z => ft (z.val * X) * (η z : ℂ)
  have hφ : Continuous φ :=
    (hc.comp (continuous_subtype_val.mul continuous_const)).mul (Units.continuous_val.comp hcont)
  have hZ : IsClosed (Subgroup.center σ.Extension : Set σ.Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hemb : Topology.IsClosedEmbedding (fun z : Subgroup.center σ.Extension => z.val * X) :=
    (Homeomorph.mulRight X).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  have hφk : HasCompactSupport φ :=
    (hk.comp_isClosedEmbedding hemb).mul_right (f' := fun z => (η z : ℂ))
  have hφs (z : Subgroup.center σ.Extension) (hz : z ∉ β.range) : φ z = 0 := by
    suffices ht : ft (z.val * X) = 0 by simp [φ, ht]
    by_contra ht
    have hX : X ∈ determinantPowerPreimage σ n := by
      change projection σ (kpTwistedStarMap hn κ H c x) ∈ determinantPowerSubgroup n r F
      rw [projection_kpTwistedStarMap, mem_determinantPowerSubgroup]
      exact ⟨_, (map_pow _ _ _).symm⟩
    have hz' := (determinantPowerPreimage σ n).mul_mem_cancel_right hX |>.mp (hs _ ht)
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hσ hr hsk hn hA
      hrad z.property hz'
    apply hz
    refine ⟨(z.val.left, b), Subtype.ext ?_⟩
    change inl σ z.val.left * scalarPowerLift σ n b = z.val
    rw [scalarPowerLift, hb, ← ha, inl_mul_sectionMap]
  change (∫ z, φ z ∂ν) = glCentralAverage μ ω
    (ψ.val ∘ kpTwistedStarMap hn κ H c) x
  rw [hμ φ hφ hφk hφs, glCentralAverage]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hstar : kpTwistedStarMap hn κ H c (scalar z * x) = scalarPowerLift σ n z * X := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact kpTwistedStarMap_scalar_mul_of_even hn heven hζ κ H c hA hH hsk hσ z x
        (kpStarSignScalarLaw_of_regular_pow x heven hx z)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn hodd κ H c hA hσ z x
  have hz (a : rootsOfUnity n F) : φ (β (a, z)) =
      ft (inl σ a * kpTwistedStarMap hn κ H c (scalar z * x)) * (ε.val a : ℂ) * (ω z : ℂ) := by
    let u : Subgroup.center σ.Extension := ⟨inl σ a, σ.inl_mem_center a⟩
    let w : Subgroup.center σ.Extension := ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩
    change ft (inl σ a * scalarPowerLift σ n z * X) * (η (u * w) : ℂ) = _
    rw [map_mul, show η u = ε.val a from hε a, show η w = ω z from hη z _,
      Units.val_mul, hstar, mul_assoc, mul_assoc]
  change (∑ a, φ (β (a, z))) = ψ (kpTwistedStarMap hn κ H c (scalar z * x)) * (ω z : ℂ)
  simp_rw [hz]
  rw [← Finset.sum_mul, he]

namespace KPTracePlace
open JacquetLanglands BaseChange
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
set_option quotPrecheck false
local notation "Z" => Subgroup.center p.E
local notation "P" => (determinantPowerPreimage p.G n : Set p.E)
local notation "S" => kpTwistedStarMap p.hn p.K p.H c

/-- Simultaneous matching for the given covering measure. -/
def MatchesWith (ν : Measure Z) (x : p.Test) : Prop :=
  ∀ ω : p.Fˣ →* ℂˣ, IsOpen (ω.ker : Set p.Fˣ) →
    AreKPCentralAverageMatching p.hn p.K p.H c p.ε p.μZ ν ω x.1 x.2

/-- Unaveraged matching with the coefficient sum. -/
def OrbitalPair (x : p.Test) : Prop :=
  KPStarOrbitalMatch p.hn p.K p.H c x.1 (fun y => ∑ a, x.2 (inl p.G a * y) * (p.ε.val a : ℂ))

def powerPart (f : SchwartzBruhat p.E) : SchwartzBruhat p.E :=
  let h : IsClopen P := (determinantPowerPreimageOpenSubgroup n p.G p.hn p.D).isClopen
  cutOff f h.isOpen h.isClosed.isOpen_compl disjoint_compl_right (by simp)

theorem powerPart_apply (f : SchwartzBruhat p.E) (y : p.E) :
    p.powerPart f y = (P).indicator f y := rfl

theorem star_mem (x : p.Lin) : S x ∈ P := by
  change projection p.G (S x) ∈ determinantPowerSubgroup n (r+1) p.F
  rw [projection_kpTwistedStarMap,mem_determinantPowerSubgroup]
  exact ⟨_,(map_pow _ _ _).symm⟩

theorem star_conj_mem (x : p.Lin) (y : p.E) : y⁻¹ * S x * y ∈ P := by
  change y⁻¹ * S x * y ∈ determinantPowerPreimage p.G n
  rw [← p.detClass_eq_one,map_mul,map_mul,map_inv,(p.detClass_eq_one _).mpr (p.star_mem x)]
  exact (congrArg (· * p.detClass y) (mul_one (p.detClass y)⁻¹)).trans (inv_mul_cancel _)

theorem star_orbitalPair (x : p.Star) : p.OrbitalPair x.val := by
  apply kpHeckeIntegralIdentity_of_pointwise
  intro t ht
  rw [x.property.2,kpStarPullback,mul_div_cancel₀ _ (kpWeylFactor_regular (kpRegular_of_regular_pow ht)).1]

/-- Only the determinant-power part contributes to the unaveraged identity. -/
theorem orbitalPair_powerPart {x : p.Test} (hx : p.OrbitalPair x) :
    p.OrbitalPair (x.1,p.powerPart x.2) := by
  intro t ht ν hr hv
  have he (u : p.E) (a : rootsOfUnity n p.F) :
      p.powerPart x.2 (inl p.G a * (u⁻¹ * S t * u)) = x.2 (inl p.G a * (u⁻¹ * S t * u)) := by
    rw [powerPart_apply,Set.indicator_of_mem]
    refine (determinantPowerPreimage p.G n).mul_mem ?_ (p.star_conj_mem t u)
    change projection p.G (inl p.G a) ∈ determinantPowerSubgroup n (r+1) p.F
    rw [projection_inl]; exact Subgroup.one_mem _
  simp only [coverOrbitalIntegral,he]
  exact hx t ht ν hr hv

/-- A coefficient-normalized measure gives central matching after restriction. -/
def PowerPartMatchStatement : Prop :=
  ∀ {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
    (ν : Measure (Subgroup.center p.E)) [ν.IsHaarMeasure], p.CoefficientMeasure p.μZ ν →
    ∀ x : p.Test, p.OrbitalPair x → p.MatchesWith ν (x.1,p.powerPart x.2)

theorem powerPartMatch : PowerPartMatchStatement := by
  intro r n _ c p ν _ hν x hx
  refine matching_of_restriction (Nat.succ_pos r) p.hn p.hζ p.K p.H c p.hH p.diagonal p.D
    p.μZ ν hν p.ε x.1 (p.powerPart x.2) ?_ (p.orbitalPair_powerPart hx)
  intro y hy
  by_contra hn
  exact hy (by rw [powerPart_apply,Set.indicator_of_notMem hn])

end KPTracePlace
end Langlands.KazhdanPatterson
