import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetPowerTrace
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair

/-! # Orbital matching on determinant powers and central averages -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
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
open private test_mem from Langlands.Covering.KazhdanPatterson.KPMatrixPowerTransfer
open HarmonicAnalysis.Distribution (IsAntiGenuine isAntiGenuine_antiGenuineProjection)
open NormalizedTwoCocycle.Extension (projection_sectionMap)
open QuotientIntegration UnitConjugation
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "R" => Matrix (Fin r) (Fin r) F
local notation "G" => GeneralLinear r F

/-- Only anti-genuine tests supported over determinant powers need transfer. -/
def HasKPDetPowerTransfer (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : Prop :=
  letI := D.topology
  let σ := κ.pointwiseMul (determinantTwist H c)
  ∀ φ : SchwartzBruhat σ.Extension, IsAntiGenuine (inl σ) ε.val φ →
    (∀ y, φ y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
    ∃ f : SchwartzBruhat G, KPStarOrbitalMatch hn κ H c f φ

variable [CharZero F] {c : ℤ}

/-- The twist parameter in the arithmetic hypothesis for descent can be
chosen independently of the twist of the actual cover. -/
theorem HasKPDetPowerTransfer.of_coprime (hcop : ∀ i, 1 < i → i ≤ r → Nat.Coprime n i)
    (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) : HasKPDetPowerTransfer hn κ H c D ε := by
  have h : KPMezoAssumptionOne n r 0 := by
    intro i hi hle
    refine ⟨hcop i hi hle, ?_⟩
    have hsub : Nat.Coprime n (i-1) := by
      by_cases htwo : i = 2
      · rw [htwo]; exact Nat.coprime_one_right _
      exact hcop (i-1) (by omega) (by omega)
    rw [show (i : ℤ) * (1 + 2 * 0) - 1 = ((i-1 : ℕ) : ℤ) by omega]
    exact hsub
  have hprim := (mem_primitiveRoots (Nat.pos_of_ne_zero (by exact_mod_cast hn : n ≠ 0))).mp hζ.choose_spec
  let := D.topology
  let σ := κ.pointwiseMul (determinantTwist H c)
  intro φ _ _
  let p := kpTwistedStarMap hn κ H c
  have hp : Continuous p := by
    by_cases hr' : 2 ≤ r
    · exact continuous_kpTwistedStarMap_of_odd hn κ H c D (h 2 (by decide) hr').1.odd_of_right
    apply continuous_iff_continuousAt.mpr
    intro x
    apply kpRegularStarContinuity hn κ H c D x
    apply Irreducible.separable
    apply Polynomial.irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, show r = 1 by omega, Nat.cast_one]
  have hc (u : σ.Extension) (z : G) : p (projection σ u * z * (projection σ u)⁻¹) =
      u * p z * u⁻¹ := by
    have he := kpTwistedStarMap_conj hn κ H c (projection σ u⁻¹) z
    change p ((projection σ u⁻¹)⁻¹ * z * projection σ u⁻¹) =
      (sectionMap σ (projection σ u⁻¹))⁻¹ * p z * sectionMap σ (projection σ u⁻¹) at he
    rw [sectionMap_inv_mul_mul_eq_of_projection, map_inv, inv_inv, inv_inv] at he
    exact he
  let : NeZero r := ⟨hr.ne'⟩
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : T2Space F := LocalFieldTopology.t2Space F
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : LocallyCompactSpace G :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)).locallyCompactSpace
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨b, hb, hm⟩ := kpCoverPowerTransfer (D := D) Matrix.toLinAlgEquiv' h (by simp) hprim hn
    (Measure.haar : Measure G) hA p hp (projection_kpTwistedStarMap hn κ H c) hc φ
  exact ⟨⟨_, test_mem n b hb⟩, fun x hx => kpMatrixHecke (D := D) (hm x.val) hx⟩

/-- Simultaneous normalization for the fibre formula and the comparison
of central averages for all compatible pairs. -/
theorem HasKPDetPowerTransfer.central [NeZero n] [Fintype (rootsOfUnity n F)]
    (hr : 0 < r) (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle G (rootsOfUnity n F)) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ ε : FaithfulCoefficientCharacter (rootsOfUnity n F), HasKPDetPowerTransfer hn κ H c D ε →
      ∀ ft : SchwartzBruhat σ.Extension, (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n) →
        ∃ f : SchwartzBruhat G,
          PowerTransfer.AveragedMatch hn κ H c ε ((Fintype.card (rootsOfUnity n F) : ℂ)⁻¹ • f.val) ft ∧
          ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft := by
  intro σ hσ D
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
  refine ⟨ν,hν,?_⟩
  intro ε hm ft hs
  let N := (Fintype.card (rootsOfUnity n F) : ℂ)
  have hnz : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let b := antiGenuineProjection (inl σ) ε.val ft
  let ψ := N • b
  have he (y : σ.Extension) : ψ y = ∑ a, ft (inl σ a * y) * (ε.val a : ℂ) := by
    change N * antiGenuineProjection (inl σ) ε.val ft y = _
    rw [antiGenuineProjection_apply, mul_inv_cancel_left₀ hnz]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have ha : IsAntiGenuine (inl σ) ε.val ψ := by
    intro a y
    change N * b (inl σ a * y) = _ * (N * b y)
    rw [show b (inl σ a * y) = _ from isAntiGenuine_antiGenuineProjection (inl σ) ε.val ft a y]
    exact mul_left_comm _ _ _
  have hψ (y : σ.Extension) (hy : ψ y ≠ 0) : y ∈ determinantPowerPreimage σ n := by
    rw [he] at hy
    obtain ⟨a,_,ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hu := hs _ (left_ne_zero_of_mul ha')
    change projection σ (inl σ a * y) ∈ determinantPowerSubgroup n r F at hu
    rw [map_mul,projection_inl,one_mul] at hu
    exact hu
  obtain ⟨f,h⟩ := hm ψ ha hψ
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
end Langlands.KazhdanPatterson
