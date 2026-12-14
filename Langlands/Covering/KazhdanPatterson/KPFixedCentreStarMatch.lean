import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity
import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest

/-! # Pointwise matching and recovery of central averages on regular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands
open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl inl_mul_sectionMap)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "G" => GeneralLinear r F
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "X" => kpTwistedStarMap hn κ H c

/-- Pointwise matching on regular powers, with vanishing of the linear function
at all roots of singular powers. The functions may already be centrally averaged. -/
def IsKPPowerMatch (f : G → ℂ) (ft : (σ).Extension → ℂ) : Prop :=
  (∀ x, f x ≠ 0 → IsRegularSemisimple (x ^ n)) ∧
  ∀ x : G, IsRegularSemisimple (x ^ n) →
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) * ft (X x) = (kpWeylDiscriminantFactor x : ℂ) * f x

section Existence

variable [CharZero F] [NeZero n] [Fintype (rootsOfUnity n F)]

set_option maxHeartbeats 1300000 in
/-- One measure on the full covering centre gives pointwise matching for
all regular power tests and all compatible smooth central characters. -/
theorem exists_kpPowerMatch (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hσ : ∀ t u : Fin r → Fˣ, (σ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (D : LocalSplitData (projection σ)) :
    letI := D.topology
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center (σ).Extension)]
      [BorelSpace (Subgroup.center (σ).Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center (σ).Extension), ν.IsHaarMeasure ∧
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ft : SchwartzBruhat (σ).Extension),
        Function.support ft ⊆ kpRegularPowerLocus σ →
        ∃ f : SchwartzBruhat G, (∀ x, f x = kpStarPullback hn κ H c ε ft x) ∧
        ∀ (ω : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ), IsOpen (ω.ker : Set Fˣ) →
          (∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = ε.val a) →
          (∀ z h, η ⟨scalarPowerLift σ n z, h⟩ = ω z) →
          IsKPPowerMatch hn κ H c (glCentralAverage μ ω f) (centerAverage ν η ft) := by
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
  intro ε ft ht
  let f : SchwartzBruhat G := ⟨_, kpStarPullback_mem hn κ H c D ε ft
    (fun _ hy => (ht hy).1) (kpRegularStarContinuity hn κ H c D)⟩
  refine ⟨f, fun _ => rfl, ?_⟩
  intro ω η hω hε hη
  constructor
  · intro x hx
    by_contra he
    apply hx
    unfold glCentralAverage
    refine (integral_congr_ae (g := fun _ => (0 : ℂ)) (Filter.Eventually.of_forall fun z => ?_)).trans (integral_zero _ _)
    change kpStarPullback hn κ H c ε ft (scalar z * x) * _ = 0
    rw [kpStarPullback, Finset.sum_eq_zero, mul_zero, zero_div, zero_mul]
    intro a _
    apply mul_eq_zero_of_left
    by_contra hf
    have hy := (ht hf).1
    have hc : Commute (scalar z) x := Matrix.GeneralLinearGroup.scalar_commute z x
    rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap, hc.mul_pow, ← map_pow] at hy
    apply he
    simpa only [map_inv, inv_mul_cancel_left] using
      BaseChange.isRegularSemisimple_scalar_mul hy ((z ^ n)⁻¹)
  have hc := ft.continuous
  have hk := ft.hasCompactSupport
  have hs (y) (hy : ft y ≠ 0) : y ∈ determinantPowerPreimage σ n := by
    obtain ⟨x, hx⟩ := (ht hy).2
    change projection σ y ∈ determinantPowerSubgroup n r F
    rw [hx, mem_determinantPowerSubgroup, map_pow]
    exact ⟨_, rfl⟩
  have h (x : G) (hx : IsRegularSemisimple (x ^ n)) :
      (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
        (∑ a : rootsOfUnity n F, ft (inl σ a * X x) * (ε.val a : ℂ)) =
        (kpWeylDiscriminantFactor x : ℂ) * f x := by
    change _ = _ * kpStarPullback hn κ H c ε ft x
    rw [kpStarPullback, mul_div_cancel₀ _ (kpWeylFactor_regular (kpRegular_of_regular_pow hx)).1]
  have hsk := hilbertNormResiduePairing_skew hζ hH
  have hrad := hilbertNormResiduePairing_radical hζ hH
  have ho := isOpen_ker_of_scalarPowerLift_compatibility σ hA (ωt := η)
    (fun z => hη z _) D hr hn hω
  have hcont := continuous_of_isOpen_ker_units η ho
  intro x hx
  let Y := kpTwistedStarMap hn κ H c x
  let φ : Subgroup.center (σ).Extension → ℂ := fun z => ft (z.val * Y) * (η z : ℂ)
  have hφ : Continuous φ :=
    (hc.comp (continuous_subtype_val.mul continuous_const)).mul (Units.continuous_val.comp hcont)
  have hZ : IsClosed (Subgroup.center (σ).Extension : Set (σ).Extension) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have he : Topology.IsClosedEmbedding (fun z : Subgroup.center (σ).Extension => z.val * Y) :=
    (Homeomorph.mulRight Y).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  have hφk : HasCompactSupport φ :=
    (hk.comp_isClosedEmbedding he).mul_right (f' := fun z => (η z : ℂ))
  have hφs (z : Subgroup.center (σ).Extension) (hz : z ∉ β.range) : φ z = 0 := by
    suffices ht : ft (z.val * Y) = 0 by simp [φ, ht]
    by_contra ht
    have hX : Y ∈ determinantPowerPreimage σ n := by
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
  change _ * (∫ z, φ z ∂ν) = _ * glCentralAverage μ ω f x
  rw [hμ φ hφ hφk hφs, glCentralAverage, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hp : (scalar z * x) ^ n = scalar (z ^ n) * x ^ n := by
    have hcomm : Commute (scalar z) x := Matrix.GeneralLinearGroup.scalar_commute z x
    rw [hcomm.mul_pow, map_pow]
  have hrz : IsRegularSemisimple ((scalar z * x) ^ n) := by
    rw [hp]
    exact BaseChange.isRegularSemisimple_scalar_mul hx _
  have hstar : kpTwistedStarMap hn κ H c (scalar z * x) = scalarPowerLift σ n z * Y := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact kpTwistedStarMap_scalar_mul_of_even hn heven hζ κ H c hA hH hsk hσ z x
        (kpStarSignScalarLaw_of_regular_pow x heven hx z)
    · exact kpTwistedStarMap_scalar_mul_of_odd hn hodd κ H c hA hσ z x
  have hz (a : rootsOfUnity n F) : φ (β (a, z)) =
      ft (inl σ a * kpTwistedStarMap hn κ H c (scalar z * x)) * (ε.val a : ℂ) * (ω z : ℂ) := by
    let u : Subgroup.center (σ).Extension := ⟨inl σ a, (σ).inl_mem_center a⟩
    let w : Subgroup.center (σ).Extension := ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩
    change ft (inl σ a * scalarPowerLift σ n z * Y) * (η (u * w) : ℂ) = _
    rw [map_mul, show η u = ε.val a from hε a, show η w = ω z from hη z _,
      Units.val_mul, hstar, mul_assoc, mul_assoc]
  have hh := h _ hrz
  rw [hp, kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul,
    kpWeylDiscriminantFactor, BaseChange.weylDiscriminant_scalar_mul] at hh
  change _ * (∑ a, φ (β (a, z))) = _ * (f (scalar z * x) * (ω z : ℂ))
  simp_rw [hz]
  rw [← Finset.sum_mul, ← mul_assoc, ← mul_assoc]
  exact congrArg (fun w : ℂ => w * (ω z : ℂ)) hh

end Existence

section Recovery

private theorem star_or_zero
    [MeasurableSpace (Subgroup.center (σ).Extension)]
    {ν : Measure (Subgroup.center (σ).Extension)}
    {η : Subgroup.center (σ).Extension →* ℂˣ}
    {u : (σ).Extension → ℂ}
    (hu : Function.support u ⊆ kpRegularPowerLocus σ) {y : (σ).Extension}
    (hy : centerAverage ν η u y ≠ 0) :
    ∃ (x : G) (z : Subgroup.center (σ).Extension), IsRegularSemisimple (x ^ n) ∧ y = z.val * X x := by
  have hex : ∃ t : Subgroup.center (σ).Extension, u (t.val * y) ≠ 0 := by
    by_contra! h
    exact hy (by simp only [centerAverage, h, zero_mul, integral_zero])
  obtain ⟨t, ht⟩ := hex
  obtain ⟨hr, x, hx⟩ := hu ht
  rw [hx] at hr
  have ha : t.val * y * (X x)⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, hx, map_inv, projection_kpTwistedStarMap, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at ha
  obtain ⟨a, ha⟩ := ha
  refine ⟨x, t⁻¹ * ⟨inl σ a, (σ).inl_mem_center a⟩, hr, ?_⟩
  change y = t.val⁻¹ * inl σ a * X x
  rw [ha, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]

/-- The matching linear function determines the full central average of a
regular power test. Conversely the vanishing condition determines its values
even off the regular power locus on the linear side. -/
theorem IsKPPowerMatch.eq_iff
    [MeasurableSpace (Subgroup.center (σ).Extension)]
    [MeasurableMul (Subgroup.center (σ).Extension)]
    {ν : Measure (Subgroup.center (σ).Extension)} [ν.IsMulRightInvariant]
    {η : Subgroup.center (σ).Extension →* ℂˣ}
    {f g : G → ℂ} {u v : (σ).Extension → ℂ}
    (hu : Function.support u ⊆ kpRegularPowerLocus σ)
    (hv : Function.support v ⊆ kpRegularPowerLocus σ)
    (hf : IsKPPowerMatch hn κ H c f (centerAverage ν η u))
    (hg : IsKPPowerMatch hn κ H c g (centerAverage ν η v)) :
    f = g ↔ centerAverage ν η u = centerAverage ν η v := by
  constructor
  · rintro rfl
    funext y
    by_cases h : ∃ (x : G) (z : Subgroup.center (σ).Extension),
        IsRegularSemisimple (x ^ n) ∧ y = z.val * X x
    · obtain ⟨x, z, hx, rfl⟩ := h
      rw [centerAverage_mul, centerAverage_mul]
      exact congrArg (_ * ·) (mul_left_cancel₀ (kpWeylFactor_regular hx).1
        ((hf.2 x hx).trans (hg.2 x hx).symm))
    · exact (not_ne_iff.mp (fun h' => h (star_or_zero hn κ H c hu h'))).trans
        (not_ne_iff.mp (fun h' => h (star_or_zero hn κ H c hv h'))).symm
  · intro he
    funext x
    by_cases hx : IsRegularSemisimple (x ^ n)
    · have h := hf.2 x hx
      rw [he] at h
      exact mul_left_cancel₀ (kpWeylFactor_regular (kpRegular_of_regular_pow hx)).1
        (h.symm.trans (hg.2 x hx))
    · exact (not_ne_iff.mp (mt (hf.1 x) hx)).trans (not_ne_iff.mp (mt (hg.1 x) hx)).symm

end Recovery

end Langlands.KazhdanPatterson
