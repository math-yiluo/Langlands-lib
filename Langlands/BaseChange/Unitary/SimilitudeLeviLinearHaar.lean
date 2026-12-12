import Langlands.BaseChange.Unitary.SimilitudeLeviLinearCoordinates
import Langlands.BaseChange.Unitary.SimilitudeLeviProductBorelLevel
import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoefficientCycle
import Langlands.BaseChange.Unitary.SimilitudeSplitBorelCycle

/-! # Integral normalizations for the general linear factors of a similitude Levi -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.GeneralLinear Langlands.Shimura

namespace Langlands.BaseChange.Unitary

private theorem levelHaar_eq_map_of_mem {G P : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [SecondCountableTopology P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
    (K : CompactOpenLevel G) (e : G ≃ₜ* P) (μ : Measure P) [μ.IsHaarMeasure]
    (J : Set P) (hJ : μ J = 1) (h : ∀ x, e x ∈ J ↔ x ∈ K.subgroup) :
    Measure.haarMeasure (levelPositiveCompacts K) = Measure.map e.symm μ := by
  let : T2Space G := e.toHomeomorph.symm.t2Space
  let : LocallyCompactSpace G := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology G := e.toHomeomorph.secondCountableTopology
  have hpre : e.symm ⁻¹' (K.subgroup : Set G) = J := by
    ext y
    change e.symm y ∈ K.subgroup ↔ y ∈ J
    rw [← h, e.apply_symm_apply]
  refine KottwitzLocal.eq_map_symm_of_measure_eq_one e _ μ (K.subgroup : Set G)
    K.openSubgroup.isOpen.measurableSet Measure.haarMeasure_self ?_
  exact hpre.symm ▸ hJ

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace
  TwistedVanDijk.unipotentSubgroup_secondCountable TwistedVanDijk.unipotentSubgroup_locallyCompact

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum F n)
  (hE : IsField E.base.M) (i : E.base.unitary.W) (k : ℕ)

local notation "K" => E.base.unitary.B i
local notation "B" => BlockShape.singletons k
local notation "ρ" => E.coefficientFieldEquiv hE i
local notation "hρ" => E.continuous_coefficientFieldEquiv hE i
local notation "hρ'" => E.continuous_coefficientFieldEquiv_symm hE i

local instance leviLinearBaseFieldT2 : T2Space K := (E.base.unitary.localData i).fieldT2

/-- The leading block over the base coefficient field, identified by evaluation. -/
abbrev linearBlockBaseEquiv : GeneralLinear k E.base.M ≃ₜ* GeneralLinear k K :=
  generalLinearRingEquiv ρ hρ hρ'

theorem coefficientFieldEquiv_mem_integers (x : E.base.M) :
    ρ x ∈ (E.base.unitary.localData i).Integers ↔ x ∈ E.base.coefficientIntegers := by
  obtain ⟨j, _, hj⟩ := E.base.exists_fixedIndex_of_isField hE
  exact ⟨fun hx w => by
    obtain rfl : w = i := (hj w).trans (hj i).symm
    exact hx, fun hx => hx i⟩

theorem linearBlockBaseEquiv_mem_level (g : GeneralLinear k E.base.M) :
    E.linearBlockBaseEquiv hE i k g ∈ TwistedVanDijk.integralGL K k ↔
      g ∈ (E.base.linearBlockLevel k).subgroup := by
  change E.linearBlockBaseEquiv hE i k g ∈
    GeneralLinearGroup.integralSubgroup _ (E.base.unitary.localData i).Integers ↔
    g ∈ GeneralLinearGroup.integralSubgroup _ E.base.coefficientIntegers
  simp only [GeneralLinearGroup.mem_integralSubgroup, ← map_inv,
    linearBlockBaseEquiv, generalLinearRingEquiv_apply_apply, E.coefficientFieldEquiv_mem_integers hE i]

/-- The base block chart preserves the volume-one Haar normalization. -/
theorem linearBlockHaar_eq_map_base :
    Measure.haarMeasure (levelPositiveCompacts (E.base.linearBlockLevel k)) =
      Measure.map (E.linearBlockBaseEquiv hE i k).symm (baseIntegralLinearHaar K k) := by
  have hK : baseIntegralLinearHaar K k (TwistedVanDijk.integralGL K k) = 1 :=
    integralLinearHaar_integralSubgroup (E.base.unitary.localData i).Integers
      (E.base.unitary.localData i).isOpen_integers (E.base.unitary.localData i).isCompact_integers
  exact levelHaar_eq_map_of_mem _ _ _ _ hK (E.linearBlockBaseEquiv_mem_level hE i k)

/-- The base diagonal chart carries the torus Haar to that of the singleton Levi. -/
theorem diagonalBlockHaar_eq_map_base :
    Measure.haarMeasure (levelPositiveCompacts (E.base.diagonalBlockLevel k)) =
      Measure.map (linearDiagonalRingEquiv k ρ hρ hρ').symm (orbitalDescentLeviHaar K B) := by
  let : BorelSpace ((B).Levi K) := Pi.borelSpace
  let : (orbitalDescentLeviHaar K B).IsHaarMeasure := by
    unfold orbitalDescentLeviHaar
    infer_instance
  refine levelHaar_eq_map_of_mem _ _ _ _ (orbitalDescentLeviHaar_integral K B) fun t => ?_
  simp only [Set.mem_ofPred_eq, SimilitudeModel.diagonalBlockLevel]
  change (∀ a, linearDiagonalRingEquiv k ρ hρ hρ' t a ∈
    TwistedVanDijk.integralGL K ((B).size a)) ↔ t.val ∈ (E.base.linearBlockLevel k).subgroup
  rw [← TwistedVanDijk.leviEmbedding_mem_integralGL_iff]
  let t' : (B).leviSubgroup E.base.M := t
  change (B).leviEmbedding K (linearDiagonalRingEquiv k ρ hρ hρ' t') ∈ _ ↔ _
  rw [linearDiagonalRingEquiv_embedding]
  exact E.linearBlockBaseEquiv_mem_level hE i k t.val

/-- The base radical chart carries the radical Haar to the standard linear Borel radical Haar. -/
theorem radicalBlockHaar_eq_map_base :
    Measure.haarMeasure (levelPositiveCompacts (E.base.upperUnipotentBlockLevel k)) =
      Measure.map (linearRadicalRingEquiv k ρ hρ hρ').symm (orbitalDescentRadicalHaar (E := K) B) := by
  refine levelHaar_eq_map_of_mem _ _ _ _ (orbitalDescentRadicalHaar_integral B) fun u => ?_
  simp only [Set.mem_ofPred_eq, SimilitudeModel.upperUnipotentBlockLevel, mem_levelOfClosedSubgroup_iff]
  rw [linearRadicalRingEquiv_val]
  exact E.linearBlockBaseEquiv_mem_level hE i k u.val

section Cycle

set_option quotPrecheck false

local notation "A" => E.coefficientCycle hE i
local notation "D" => E.coefficientCoordinates hE i
local notation "J" => Fin ((A).lengthPred + 1)
local notation "R" => (D).B (A).index
local notation "c" => (A).coordinates.toRingEquiv
local notation "hc" => (A).continuous_coordinates

theorem continuous_coefficientCycleRingEquiv_symm : Continuous (c).symm :=
  (A).continuous_coordinates_symm

local notation "hc'" => E.continuous_coefficientCycleRingEquiv_symm hE i

local instance leviLinearCycleFieldT2 : T2Space R := ((D).localData (A).index).fieldT2

theorem linearBlockEquivPi_eq_coefficientCycle (g : GeneralLinear k E.upper.M) :
    generalLinearEquivPi k c hc hc' g = (A).linearCoordinates k g := by
  funext j
  apply Units.ext
  ext a b
  rfl

theorem linearBlockEquivPi_mem_level (g : GeneralLinear k E.upper.M) :
    (∀ j, generalLinearEquivPi k c hc hc' g j ∈ TwistedVanDijk.integralGL R k) ↔
      g ∈ (E.upper.linearBlockLevel k).subgroup := by
  rw [E.linearBlockEquivPi_eq_coefficientCycle hE i k g]
  exact (A).linearCoordinates_integral_iff k g

/-- The upper block Haar is the integral Haar of the étale coefficient algebra. -/
theorem linearBlockHaar_eq_etaleIntegral :
    Measure.haarMeasure (levelPositiveCompacts (E.upper.linearBlockLevel k)) =
      etaleIntegralLinearHaar D k := rfl

set_option maxHeartbeats 900000 in
/-- The upper diagonal Haar factors as the normalized field Levi measures along the cycle. -/
theorem diagonalBlockHaar_eq_map_cycle :
    Measure.haarMeasure (levelPositiveCompacts (E.upper.diagonalBlockLevel k)) =
      Measure.map (linearDiagonalEquivPi k c hc hc').symm
        (Measure.pi fun _ : J => orbitalDescentLeviHaar R B) := by
  let μ (_ : J) := orbitalDescentLeviHaar R B
  let I : Set ((B).Levi R) := {m | ∀ a, m a ∈ standardMaximalCompact R ((B).size a)}
  let : BorelSpace ((B).Levi R) := Pi.borelSpace
  let : BorelSpace (J → (B).Levi R) := Pi.borelSpace
  have hMH : ∀ j, (μ j).IsHaarMeasure := fun _ => by
    unfold μ orbitalDescentLeviHaar
    infer_instance
  have hMF : ∀ j, SigmaFinite (μ j) := fun _ => by
    unfold μ orbitalDescentLeviHaar
    infer_instance
  let : MeasurableMul ((B).Levi R) := ⟨fun _ => (continuous_const.mul continuous_id).measurable,
    fun _ => (continuous_id.mul continuous_const).measurable⟩
  let : ∀ j, MeasurableMul ((fun _ : J => (B).Levi R) j) := fun _ => inferInstance
  let : (Measure.pi μ).IsHaarMeasure := by
    exact @Measure.pi.isHaarMeasure _ _ _ _ μ hMF _ _ hMH _
  have hI : (Measure.pi μ) (Set.univ.pi fun _ : J => I) = 1 := by
    rw [@Measure.pi_pi _ _ _ _ μ hMF]
    have hmass (j : J) : μ j I = 1 := orbitalDescentLeviHaar_integral R B
    simp only [hmass, Finset.prod_const_one]
  refine levelHaar_eq_map_of_mem _ _ _ _ hI fun t => ?_
  let t' : (B).leviSubgroup E.upper.M := t
  change (linearDiagonalEquivPi k c hc hc' t') ∈ Set.univ.pi (fun _ : J => I) ↔
    t'.val ∈ (E.upper.linearBlockLevel k).subgroup
  rw [Set.mem_univ_pi]
  change (∀ j, ∀ a, linearDiagonalEquivPi k c hc hc' t' j a ∈
    TwistedVanDijk.integralGL R ((B).size a)) ↔ _
  refine (forall_congr' fun j =>
    (TwistedVanDijk.leviEmbedding_mem_integralGL_iff B _).symm.trans ?_).trans
      (E.linearBlockEquivPi_mem_level hE i k t'.val)
  exact Iff.of_eq (congrArg (fun g : GeneralLinear k R => g ∈ TwistedVanDijk.integralGL R k)
    (linearDiagonalEquivPi_embedding k c hc hc' t' j))

set_option maxHeartbeats 900000 in
/-- The upper radical Haar factors as the normalized field radical measures along the cycle. -/
theorem radicalBlockHaar_eq_map_cycle :
    Measure.haarMeasure (levelPositiveCompacts (E.upper.upperUnipotentBlockLevel k)) =
      Measure.map (linearRadicalEquivPi k c hc hc').symm
        (Measure.pi fun _ : J => orbitalDescentRadicalHaar (E := R) B) := by
  let μ (_ : J) := orbitalDescentRadicalHaar (E := R) B
  let I : Set ((B).unipotentSubgroup R) := {u | u.val ∈ TwistedVanDijk.integralGL R k}
  let : ∀ j, (μ j).IsHaarMeasure := fun _ => orbitalDescentRadicalHaar_isHaarMeasure B
  let : ∀ j, SigmaFinite (μ j) := fun _ => inferInstance
  let : (Measure.pi μ).IsHaarMeasure := inferInstance
  have hI : (Measure.pi μ) (Set.univ.pi fun _ : J => I) = 1 := by
    rw [Measure.pi_pi]
    have hmass (j : J) : μ j I = 1 := orbitalDescentRadicalHaar_integral B
    simp only [hmass, Finset.prod_const_one]
  refine levelHaar_eq_map_of_mem _ _ _ _ hI fun u => ?_
  rw [Set.mem_univ_pi]
  change (∀ j, (linearRadicalEquivPi k c hc hc' u j).val ∈ TwistedVanDijk.integralGL R k) ↔
    u.val ∈ (E.upper.linearBlockLevel k).subgroup
  exact E.linearBlockEquivPi_mem_level hE i k u.val

end Cycle

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
