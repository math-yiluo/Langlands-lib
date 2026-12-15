import Langlands.BaseChange.AuxiliaryAdditiveCharacter
import Langlands.BaseChange.CentralCharacterOrbitalDensity
import Langlands.BaseChange.EllipticCentralOrbitalFubini
import Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionProof

/-! # Recovering orbital integrals from central averages on one determinant slice -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel
open scoped Classical

universe u

/-- On a compact open subgroup, a finite family of unitary characters of the
whole group recovers integration over any smaller open subgroup. -/
def CyclicInductionCentralFourier : Prop :=
  ∀ (C : Type u) [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsHaarMeasure]
    (K U : Subgroup C), IsCompact (K : Set C) → U ≤ K → IsOpen (U : Set C) →
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → C →* ℂˣ) (c : ℂ),
      c ≠ 0 ∧ (∀ i z, ‖(χ i z : ℂ)‖ = 1) ∧ (∀ i, IsOpen ((χ i).ker : Set C)) ∧
      ∀ f : C → ℂ, (∀ z ∉ K, f z = 0) → (∀ u ∈ U, ∀ z, f (u * z) = f z) →
        ∑ i, (∫ z, (χ i z : ℂ) * f z ∂μ) = c * f 1

theorem cyclicInductionCentralFourier : CyclicInductionCentralFourier.{u} := by
  intro C _ _ _ _ _ _ μ _ K U hK hUK hU
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Q := K ⧸ U.subgroupOf K
  let q : K →* Q := QuotientGroup.mk' _
  have : Finite Q := Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
  let : Fintype (Additive Q) := Fintype.ofFinite _
  let ι := AddChar (Additive Q) ℂ
  let θ (i : ι) : K →* Circle := {
    toFun := fun z => ResidueRigidity.addCharToCircle i (Additive.ofMul (q z))
    map_one' := by simp
    map_mul' := by intro x y; rw [map_mul, ofMul_mul, AddChar.map_add_eq_mul] }
  choose ψ hψ using fun i => exists_circle_character_extension K.subtype K.subtype_injective (θ i)
  let χ (i : ι) := Circle.toUnits.comp (ψ i)
  have hχ (i : ι) (z : K) : (χ i z : ℂ) = i (Additive.ofMul (q z)) := by
    change (ψ i (K.subtype z) : ℂ) = _
    rw [← MonoidHom.comp_apply, hψ]
    rfl
  have hq (z : K) : Additive.ofMul (q z) = 0 ↔ z.val ∈ U := by
    change q z = 1 ↔ z ∈ U.subgroupOf K
    exact QuotientGroup.eq_one_iff _
  have hker (i : ι) : U ≤ (χ i).ker := by
    intro z hz
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    rw [show (χ i z : ℂ) = _ from hχ i ⟨z,hUK hz⟩, (hq _).mpr hz]
    exact AddChar.map_zero_eq_one i
  let N : ℂ := Fintype.card (Additive Q)
  have hcpt : IsCompact (U : Set C) := hK.of_isClosed_subset (Subgroup.isClosed_of_isOpen U hU) hUK
  have hv : μ.real (U : Set C) ≠ 0 :=
    (ENNReal.toReal_pos (hU.measure_pos μ ⟨1,U.one_mem⟩).ne' hcpt.measure_ne_top).ne'
  refine ⟨ι,inferInstance,χ,N * (μ.real (U : Set C) : ℂ),
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Complex.ofReal_ne_zero.mpr hv),
    fun i z => Circle.norm_coe _, fun i => Subgroup.isOpen_mono (hker i) hU, ?_⟩
  intro f hf hfi
  have hi (i : ι) : Integrable (fun z => (χ i z : ℂ) * f z) μ := by
    have hl : IsLocallyConstant (fun z => (χ i z : ℂ) * f z) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      have ht : ContinuousAt (fun y => y * z⁻¹) z := continuousAt_id.mul continuousAt_const
      filter_upwards [ht.preimage_mem_nhds (t := (U : Set C))
        (by simpa using hU.mem_nhds U.one_mem)] with y hy
      have h1 : χ i (y * z⁻¹) = 1 := hker i hy
      have h2 := hfi (y * z⁻¹) hy z
      rw [inv_mul_cancel_right] at h2
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      rw [h1,h2]
    exact hl.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hK
      (fun z hz => by by_contra hn; exact hz (by simp [hf z hn])))
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hsum : (fun z => ∑ i, (χ i z : ℂ) * f z) =
      (U : Set C).indicator (fun _ => N * f 1) := by
    funext z
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ K
    · let w : K := ⟨z,hz⟩
      rw [Finset.sum_congr rfl (fun i _ => hχ i w), AddChar.sum_apply_eq_ite]
      by_cases hu : z ∈ U
      · rw [ite_eq_left ((hq w).mpr hu), Set.indicator_of_mem hu]
        simpa only [mul_one] using congrArg (N * ·) (hfi z hu 1)
      · rw [ite_eq_right (mt (hq w).mp hu), zero_mul, Set.indicator_of_notMem hu]
    · rw [hf z hz, mul_zero, Set.indicator_of_notMem (mt (@hUK z) hz)]
  rw [hsum, integral_indicator hU.measurableSet, setIntegral_const, Complex.real_smul]
  ring

/-- A finite sum of unitary central averages gives the orbital integral modulo
    the center on elliptic elements of determinant degree zero. -/
theorem exists_centralOrbitalAverage_sum (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [OpensMeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    [IsFiniteMeasureOnCompacts μQ] (h : SchwartzBruhat (GeneralLinear n F))
    (hh : ∀ g, (determinantOrder F n g).toAdd ≠ 0 → h g = 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (χ : ι → Subgroup.center (GeneralLinear n F) →* ℂˣ) (c : ℂ),
      c ≠ 0 ∧ (∀ i z, ‖(χ i z : ℂ)‖ = 1) ∧
      ∀ x : GeneralLinear n F, IsRegularElliptic x → (determinantOrder F n x).toAdd = 0 →
        ∑ i, centralOrbitalAverage (χ i) μZ μQ h x =
          c * ∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let C := Subgroup.center (GeneralLinear n F)
  let K := ((determinantOrder F n).comp C.subtype).ker
  have hK : IsCompact (K : Set C) := by
    rw [show (K : Set C) = {z : C | (determinantOrder F n z).toAdd = 0} from
      Set.ext fun z => mem_ker_center_determinantOrder_iff z]
    exact isCompact_center_determinantOrder_eq_zero hn
  obtain ⟨U,hUK,hU,_,_,hu⟩ := exists_foldingSubgroup hn 1 (by simp) h
  let : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  obtain ⟨ι,hi,χ,c,hc,hχ,hker,hs⟩ := cyclicInductionCentralFourier C μZ K U hK hUK hU
  refine ⟨ι,hi,χ,c,hc,hχ,?_⟩
  intro x hx hd
  let f (z : C) := ∫ q, h (z.val * (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μQ
  have hf (z : C) (hz : z ∉ K) : f z = 0 := by
    have hz' := mt (mem_ker_center_determinantOrder_iff z).mpr hz
    unfold f
    refine (integral_congr_ae (g := fun _ => (0 : ℂ)) ?_).trans (integral_zero _ _ )
    filter_upwards with q
    apply hh
    simpa only [map_mul, map_inv, toAdd_mul, toAdd_inv, hd, add_zero, add_neg_cancel] using hz'
  have hfi (u : C) (hu' : u ∈ U) (z : C) : f (u * z) = f z := by
    unfold f
    apply integral_congr_ae
    filter_upwards with q
    simpa only [Subgroup.coe_inv, inv_inv, Subgroup.coe_mul, mul_assoc] using
      hu u⁻¹ (U.inv_mem hu') (z.val * (Quotient.out q * x * (Quotient.out q)⁻¹))
  calc
    _ = ∑ i, ∫ z, (χ i z : ℂ) * f z ∂μZ := Finset.sum_congr rfl fun i _ =>
      centralOrbitalAverage_eq_integral_center F n hn (χ i)
        (continuous_centralCharacter_of_isOpen_ker _ (hker i)) μZ μQ h h.continuous
        h.hasCompactSupport x hx
    _ = c * f 1 := hs f hf hfi
    _ = _ := by simp [f]

end Langlands.BaseChange
