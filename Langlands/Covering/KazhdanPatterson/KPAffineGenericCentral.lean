import Langlands.Covering.KazhdanPatterson.KPAffineGenericMatch
import Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Central averaging of the matching pair for one affine character -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory AffineGeneric GeneralLinear ValuativeRel LocalField KTheory
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
attribute [local instance] trivialCoefficientAction
open HarmonicAnalysis Filter _root_.Topology
open HarmonicAnalysis.Distribution (antiGenuineProjection antiGenuineProjection_apply)
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
open private affine_det from Langlands.Covering.KazhdanPatterson.KPAffineMatching

set_option maxHeartbeats 1200000 in
/-- One measure on the covering centre works for all orbital matches with the
coefficient sum of a test supported over determinant powers. -/
theorem kpCentralMatching_of_orbital :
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
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
        (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat σ.Extension),
        (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        KPStarOrbitalMatch hn κ H c f (fun y => ∑ a, ft (inl σ a * y) * (ε.val a : ℂ)) →
        ∀ (ω : Fˣ →* ℂˣ), IsOpen (ω.ker : Set Fˣ) →
          AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft := by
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
  refine ⟨ν, hν, ?_⟩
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

/-- Central matching for a single affine generic character. -/
def KPAffineGenericCentralStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹ →
    let σ := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ (S : Subgroup σ.Extension) (ho : IsOpen (S : Set σ.Extension))
        (hc : IsCompact (S : Set σ.Extension)),
        S.map (projection σ) = iwahoriRadical m → Set.InjOn (projection σ) S →
        (∀ y, y ∈ S ↔ ∃ z : σ.Extension, projection σ z ∈ iwahoriRadical m ∧ z ^ n = y) →
        ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
        IsOpen (ω.ker : Set Fˣ) →
        ∀ (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ) (r : Fin (m+1) → Residue F),
        Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → (∀ i, r i ≠ 0) →
        AreKPCentralAverageMatching hn K H c ε μ ν ω (kpAffineRootSum n ϖ ψ r)
          (kpAffinePullback S ho hc D.continuous_projection (affineGenericTest ϖ ψ r))

theorem kpAffineGenericCentral : KPAffineGenericCentralStatement := by
  intro F _ _ _ _ _ m n _ _ hn hζ K H c hH σ hdiag habs D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ _ _ μ _
  obtain ⟨ν, hν, hmatch⟩ := kpCentralMatching_of_orbital (Nat.succ_pos m) hn hζ K H c hH hdiag D μ
  refine ⟨ν, hν, ?_⟩
  intro S ho hc hs hi hs' ε ω hω ϖ ψ r hϖ hψ hr
  refine hmatch ε _ _ ?_ (kpAffineGenericMatch hn hζ K H c hH hdiag habs hi hs' ε hϖ hψ hr) ω hω
  intro y hy
  have h : y ∈ S := Classical.byContradiction fun hz => hy (kpAffinePullback.of_notMem hz _)
  have hiw : projection σ y ∈ iwahoriRadical m := by
    rw [← hs]
    exact Subgroup.mem_map_of_mem _ h
  exact affine_det (residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)) hiw

#check KPAffineGenericCentralStatement
end Langlands.KazhdanPatterson
