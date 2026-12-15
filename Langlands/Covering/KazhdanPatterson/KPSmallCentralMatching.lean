import Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
import Langlands.Covering.KazhdanPatterson.KPSmallMatrixTransfer
import Langlands.Covering.KazhdanPatterson.KPWeylFibreTransfer
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Simultaneous central and orbital matching near the identity -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory
open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open JacquetLanglands (IsRegularSemisimple)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open TraceFormula (orbitalIntegral twistedOrbitalIntegral twistedOrbitFunction)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
open HarmonicAnalysis Filter _root_.Topology
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open NormalizedTwoCocycle.Extension (projection_inl)
open private orbital_out from Langlands.Covering.KazhdanPatterson.KPTraceSingularPower

def KPSmallCentralMatchingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)], 0 < r →
  ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹ →
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∃ U ∈ 𝓝 (1 : GeneralLinear r F),
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat σ.Extension),
        (∀ y, ft y ≠ 0 → projection σ y ∈ U) → (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        ∃ f : SchwartzBruhat (GeneralLinear r F),
          PowerTransfer.AveragedMatch hn κ H c ε ((Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ • f.val) ft ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft

set_option maxHeartbeats 1800000 in
theorem kpSmallCentralMatching : KPSmallCentralMatchingStatement := by
  intro F _ _ _ _ _ r n _ _ hr hn hζ κ H c hH σ hσ D
  let := D.topology
  intro _ _ _ _ μ _
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : TopologicalSpace (rootsOfUnity n F) := ⊥
  have : DiscreteTopology (rootsOfUnity n F) := ⟨rfl⟩
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  let β := coefficientScalarPower σ H c hA hσ
  obtain ⟨ν, hν, hμ⟩ := kpCoefficientScalarMeasure hr hn σ H c hA hσ D μ
  obtain ⟨U,hU,hm⟩ := kpSmallMatrixTransfer hr ((mem_primitiveRoots (NeZero.pos n)).mp
    hζ.choose_spec) hn κ H c D
  refine ⟨ν,hν,U,hU,?_⟩
  intro ε ft ht hs
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  have hnz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let b := antiGenuineProjection (inl σ) ε.val ft
  let ψ := N • b
  have he (y : σ.Extension) : ψ y = ∑ a, ft (inl σ a * y) * (ε.val a : ℂ) := by
    change N * antiGenuineProjection (inl σ) ε.val ft y = _
    rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ hnz]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hψ (y : σ.Extension) (hy : ψ y ≠ 0) : projection σ y ∈ U := by
    rw [he] at hy
    obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hu := ht _ (left_ne_zero_of_mul ha)
    rwa [map_mul, projection_inl, one_mul] at hu
  obtain ⟨f,h⟩ := hm ψ hψ
  refine ⟨f,?_,?_⟩
  · have hb : (fun y => N⁻¹ * ∑ a, (ε.val a : ℂ) * ft (inl σ a * y)) =
        fun y => N⁻¹ * ψ y := by
      funext y
      rw [he]
      congr 1
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    unfold PowerTransfer.AveragedMatch
    rw [hb]
    intro x hx ρ hρ hR
    have hy := h x hx ρ hρ hR
    unfold coverOrbitalIntegral at hy ⊢
    rw [orbital_out] at hy ⊢
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [mul_left_comm, hy, mul_left_comm]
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

#check KPSmallCentralMatchingStatement
end Langlands.KazhdanPatterson
