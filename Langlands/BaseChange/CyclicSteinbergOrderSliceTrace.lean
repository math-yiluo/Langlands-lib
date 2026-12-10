import Langlands.BaseChange.CyclicGeometricOrderSum
import Langlands.BaseChange.CyclicInducedRotationTrace
import Langlands.BaseChange.CyclicInductionFieldUnitMatching
import Langlands.BaseChange.CyclicSteinbergColumnTrace
import Langlands.BaseChange.ParahoricOrderSliceFullConstantTerm
import Langlands.BaseChange.ParahoricOrderSliceRowTables
import Langlands.BaseChange.SatakeBlockConstantTerm
import Langlands.BaseChange.SteinbergOrderSliceTrace

/-! # The single-block trace on parahoric order slices -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open BushnellKutzko BushnellKutzko.SplitTypeJacquet
  CyclicCenteredSteinberg CyclicPrincipalSeriesDetTwist CyclicPrincipalSeriesRowFactorization
  CyclicSteinbergColumnTrace CyclicSteinbergRectangularParameters
  GeneralLinear Geometric HarmonicAnalysis Iwasawa JacquetLanglands MeasureTheory
  ParabolicConstantTerm Unramified ValuativeRel
open Conductor.OrderedUnramifiedProductComparison (data_ord)
open InducedRotationCosetTrace (distribution_conjugation_of_isMulRightInvariant
  distribution_external_piTensor_of_mass distribution_normalizedProductInduced)

universe u v

open Classical in
/-- The value of the normalized cyclic Steinberg trace on a full order slice. -/
def cyclicSteinbergOrderSliceValue {m : ℕ} (C : BlockShape (m + 1))
    (r d q : ℕ) (order : ℤ) : ℂ :=
  if (∀ j, C.size j = r) ∧ 0 ≤ order ∧ (r : ℤ) ∣ order then
    (Real.sqrt ((q : ℝ) ^ ((((m + 1 : ℕ) : ℤ) - (d + 1 : ℕ)) * order)) : ℂ)
  else 0

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel heckeGeneralLinearT2 LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "K" => F.Carrier

variable {m r d : ℕ} {π : 𝒪[K]} (hπ : Irreducible π)
  (hϖ : IsUniformizingElement (valuation K) (Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)))

include hπ hϖ in
set_option maxHeartbeats 550000 in
private theorem centered_ordinary_orderSlice_trace (h : m + 1 = r * (d + 1))
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure]
    (hμG : μG (standardMaximalCompact K (m + 1)) = 1)
    (hP : IsAdmissible (inducedSteinberg.{u, v} F h ζ))
    (C : BlockShape (m + 1)) (hdiv : ∀ i, r ∣ C.size i) (a : Kˣ) :
    Character.distribution μG (inducedSteinberg.{u, v} F h ζ) hP
      (parahoricOrderSliceTest C a) =
        cyclicSteinbergOrderSliceValue C r d (T).residueCardinality ((T).ord (a : K)) := by
  classical
  let B := rowShape h
  let ρ (i : Fin B.length) :=
    twist ((T).determinantUnramifiedCharacter (d + 1) (ζ ^ i.val))
      (steinberg.{u, v} F d).representation
  have hρ (i : Fin B.length) : IsAdmissible (ρ i) :=
    (isAdmissible_twist_iff _ _ ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1)
      (ζ ^ i.val))).mpr (steinberg_properties F d).2.isAdmissible
  let : MeasurableSpace (B.unipotentRadical K) := borel _
  let : BorelSpace (B.unipotentRadical K) := ⟨rfl⟩
  let μM := orbitalDescentLeviHaar K B
  let : μM.IsHaarMeasure := orbitalDescentLeviHaar_isHaarMeasure K B
  let : μM.IsMulRightInvariant := orbitalDescentLeviHaar_isMulRightInvariant K B
  have hμM := orbitalDescentLeviHaar_integral K B
  let μi : ∀ i : Fin B.length, Measure (GeneralLinear (B.size i) K) := fun _ => sphericalHaar F d
  let : ∀ i, (μi i).IsHaarMeasure := fun _ => inferInstanceAs (sphericalHaar F d).IsHaarMeasure
  have hμi (i : Fin B.length) : μi i (standardMaximalCompact K (B.size i)) = 1 := by
    change sphericalHaar F d (standardMaximalCompact K (d + 1)) = 1
    rw [← coe_sphericalOpenSubgroup F d]
    exact sphericalHaar_self F d
  let : ∀ i : Fin B.length, IsTopologicalGroup (GeneralLinear (B.size i) K) :=
    fun i => (T).generalLinearTopologicalGroup (B.size i)
  let : IsTopologicalGroup (B.Levi K) := (T).leviTopologicalGroup B
  let D : Distribution (B.Levi K) :=
    Character.distribution (G := B.Levi K) μM (B.blockTensor ρ)
      (FiniteTensor.isAdmissible_external ρ hρ)
  have hVD := distribution_normalizedProductInduced B ρ hρ μG hμG μM hμM
    (parahoricOrderSliceTest C a)
  change Character.distribution μG (inducedSteinberg.{u, v} F h ζ) hP
    (parahoricOrderSliceTest C a) = _ at hVD
  rw [hVD]
  change D (normalizedParabolicConstantTerm K B (parahoricOrderSliceTest C a)) = _
  rw [distribution_full_constantTerm_parahoricOrderSlice B C hπ a D
    (fun l _ ψ => distribution_conjugation_of_isMulRightInvariant μM _ _ l ψ)]
  let ν := (T).ord (a : K)
  let Q := (T).residueCardinality
  let weight := parahoricOrderSliceOrderWeight B Q
  let W : ℂ := (Real.sqrt ((Q : ℝ) ^ ((((m + 1 : ℕ) : ℤ) - (d + 1 : ℕ)) * ν)) : ℂ)
  let singleton (w : MinimalRepresentatives B C) (i : Fin B.length) : Prop :=
    parahoricOrderSliceBlockShape B C w i = BlockShape.singletons (B.size i)
  have hrow (w : MinimalRepresentatives B C) (i : Fin B.length) (k : ℕ) :
      Character.distribution (sphericalHaar F d) (ρ i) (hρ i)
          (parahoricOrderSliceTest (parahoricOrderSliceBlockShape B C w i)
            (parahoricOrderSliceOrderUnit (k : ℤ))) =
        if singleton w i then ((ζ : ℂ) ^ i.val) ^ k else 0 := by
    let ξ := (T).unramifiedCharacter (ζ ^ i.val)
    have hξ (b : Kˣ) (hb : valuation K (b : K) = 1) : ξ b = 1 := by
      change (ζ ^ i.val) ^ (T).ord (b : K) = 1
      have hb' : (T).ord (b : K) = 0 := (ord_eq_zero_iff_valuation_eq_one b).mpr hb
      rw [hb', zpow_zero]
    have hloc := isLocallyConstant_of_isOpen_ker _
      ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) (ζ ^ i.val))
    let b := parahoricOrderSliceOrderUnit (F := K) (k : ℤ)
    have hb : (T).ord (b : K) = k := ord_parahoricOrderSliceOrderUnit (F := K) _
    have ho : Conductor.UnramifiedPrincipalSeries.ord hϖ b = k :=
      (data_ord (F := K) hϖ b).symm.trans hb
    have hξb : (ξ b : ℂ) = ((ζ : ℂ) ^ i.val) ^ k := by
      change ((↑((ζ ^ i.val) ^ (T).ord (b : K))) : ℂ) = _
      rw [hb, zpow_natCast]
      simp only [Units.val_pow_eq_pow_val]
    have ht := steinbergTwistOrderSliceTrace F hπ hϖ (sphericalHaar F d)
      (hμi i) ξ hξ hloc (hρ i) (parahoricOrderSliceBlockShape B C w i) b
    refine ht.trans ?_
    exact if_congr (and_iff_left (ho.symm ▸ Int.natCast_nonneg k)) hξb rfl
  let z (x : Fin B.length → Fin (ν.toNat + 1)) : ℂ := ∏ i, ((ζ : ℂ) ^ i.val) ^ (x i).val
  let lift (x : Fin B.length → Fin (ν.toNat + 1)) (i : Fin B.length) : ℤ := (x i).val
  have htest (w : MinimalRepresentatives B C) (x : Fin B.length → Fin (ν.toNat + 1)) :
      D (parahoricOrderSliceLeviTensor B C w (lift x)) =
        if ∀ i, singleton w i then z x else 0 := by
    rw [parahoricOrderSliceLeviTensor]
    have ht := distribution_external_piTensor_of_mass
      (H := fun i : Fin B.length => GeneralLinear (B.size i) K)
      (fun i => (standardMaximalCompact K (B.size i) : Set (GeneralLinear (B.size i) K)))
      μM μi (by
        have hset : Set.univ.pi (fun i : Fin B.length =>
            (standardMaximalCompact K (B.size i) : Set _)) =
            {l : B.Levi K | ∀ i, l i ∈ standardMaximalCompact K (B.size i)} :=
          Set.ext fun _ => Set.mem_univ_pi
        rw [hset]
        exact hμM) hμi ρ hρ
      (fun i => parahoricOrderSliceTest (parahoricOrderSliceBlockShape B C w i)
        (parahoricOrderSliceOrderUnit (lift x i)))
    refine ht.trans ?_
    refine (Finset.prod_congr rfl fun i _ => hrow w i (x i).val).trans ?_
    by_cases hw : ∀ i, singleton w i
    · rw [ite_eq_left hw]
      exact Finset.prod_congr rfl fun i _ => ite_eq_left (hw i)
    · rw [ite_eq_right hw]
      obtain ⟨i, hi⟩ := not_forall.mp hw
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hwgt (x : Fin B.length → Fin (ν.toNat + 1)) (hx : x ∈ parahoricOrderSliceOrders B ν) :
      weight (lift x) = W := by
    have he : (∑ i, (((m + 1 : ℕ) : ℤ) - B.size i) * lift x i) =
        (((m + 1 : ℕ) : ℤ) - (d + 1 : ℕ)) * ν := by
      simp only [show ∀ i, B.size i = d + 1 from fun _ => rfl, ← Finset.mul_sum]
      exact congrArg (_ * ·) ((mem_parahoricOrderSliceOrders B).mp hx)
    simp only [weight, W, parahoricOrderSliceOrderWeight, he]
  have hcoef : (∑ x ∈ parahoricOrderSliceOrders B ν, z x) =
      if 0 ≤ ν ∧ (r : ℤ) ∣ ν then 1 else 0 := by
    by_cases hn : 0 ≤ ν
    · have hcast : (ν.toNat : ℤ) = ν := Int.toNat_of_nonneg hn
      have hset : parahoricOrderSliceOrders B ν =
          Finset.univ.filter (fun x : Fin B.length → Fin (ν.toNat + 1) => ∑ i, (x i).val = ν.toNat) := by
        ext x
        simp only [mem_parahoricOrderSliceOrders, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← Nat.cast_sum, ← Int.ofNat_inj, hcast]
      have hr : 0 < r := by by_contra! hr; simp [show r = 0 by omega] at h
      rw [hset]
      have hsum := cyclicGeometricOrderSum hr hζ ν.toNat
      change (∑ x ∈ Finset.univ.filter
        (fun x : Fin r → Fin (ν.toNat + 1) => ∑ i, (x i).val = ν.toNat),
          ∏ i, ((ζ : ℂ) ^ i.val) ^ (x i).val) = if r ∣ ν.toNat then 1 else 0 at hsum
      refine hsum.trans (if_congr ?_ rfl rfl)
      simp only [hn, true_and]
      simpa only [hcast] using (Int.natCast_dvd_natCast (m := r) (n := ν.toNat)).symm
    · have hempty : parahoricOrderSliceOrders B ν = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hn ?_
        rw [← (mem_parahoricOrderSliceOrders B).mp hx]
        exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
      simp [hempty, hn]
  let V := if 0 ≤ ν ∧ (r : ℤ) ∣ ν then W else 0
  calc
    _ = ∑ w : MinimalRepresentatives B C, if ∀ i, singleton w i then V else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      change (∑ x ∈ parahoricOrderSliceOrders B ν,
        weight (lift x) * D (parahoricOrderSliceLeviTensor B C w (lift x))) = _
      rw [Finset.sum_congr rfl (fun x _ => congrArg (weight (lift x) * ·) (htest w x))]
      by_cases hw : ∀ i, singleton w i
      · rw [ite_eq_left hw, ← show W * (if 0 ≤ ν ∧ (r : ℤ) ∣ ν then 1 else 0) = V from by
          simp only [V, mul_ite, mul_one, mul_zero], ← hcoef, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hw, hwgt x hx]
      · simp [hw]
    _ = _ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      change (((Finset.univ.filter (fun w : MinimalRepresentatives B C =>
        ∀ i, parahoricOrderSliceBlockShape B C w i = BlockShape.singletons (B.size i))).card : ℂ)) *
          V = _
      rw [parahoricOrderSliceRowTableCount h C hdiv]
      by_cases hs : ∀ j, C.size j = r <;>
        simp [cyclicSteinbergOrderSliceValue, V, W, Q, ← show (T).ord (a : K) = ν from rfl, hs]

/-- The column-parahoric normalization gives the single-block twisted trace
in Waldspurger V.12 (2) on every full parahoric order slice. -/
def CyclicSteinbergOrderSliceTraceStatement (h : m + 1 = r * (d + 1))
    (hr : 0 < r) (ζ : ℂˣ) (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] : Prop :=
  let P := inducedSteinberg.{u, v} F h ζ
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  let J := (rotationParahoric hπ (columnShape h hr)).toSubgroup
  IsPrimitiveRoot (ζ : ℂ) r →
    μG (standardMaximalCompact K (m + 1)) = 1 →
    ∀ (hP : IsAdmissible P) (A : (twist η P).IntertwiningMap P),
    (∀ x ∈ fixedVectors P J, A x = x) →
    ∀ (C : BlockShape (m + 1)) (a : Kˣ),
      twistedDistribution μG P hP A.toLinearMap (parahoricOrderSliceTest C a) =
        cyclicSteinbergOrderSliceValue C r d (T).residueCardinality ((T).ord (a : K))

set_option maxHeartbeats 550000 in
theorem cyclicSteinbergOrderSliceTrace (h : m + 1 = r * (d + 1)) (hr : 0 < r) (ζ : ℂˣ)
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] :
    CyclicSteinbergOrderSliceTraceStatement.{u, v} F hπ hϖ h hr ζ μG := by
  classical
  unfold CyclicSteinbergOrderSliceTraceStatement
  intro P η J hζ hμG hP A hfix C a
  by_cases hdiv : ∀ i, r ∣ C.size i
  · have hbi := parahoricOrderSliceTest_mem_biInvariant_column hπ h hr C hdiv a
    exact (CyclicSteinbergColumnTestAction.twistedDistribution_eq_of_fixed μG P hP
      A.toLinearMap hfix (parahoricOrderSliceTest C a) hbi).trans
      (centered_ordinary_orderSlice_trace F hπ hϖ h ζ hζ μG hμG hP C hdiv a)
  · have hshape : ¬ (∀ i, C.size i = r) :=
      fun hs => hdiv fun i => (hs i).symm ▸ dvd_rfl
    rw [cyclicSteinbergOrderSliceValue, ite_eq_right (fun hs => hshape hs.1)]
    let ε := (T).unramifiedCharacter ζ
    have hε (b : Kˣ) (hb : valuation K (b : K) = 1) : ε b = 1 := by
      change ζ ^ (T).ord (b : K) = 1
      have hb' : (T).ord (b : K) = 0 := (ord_eq_zero_iff_valuation_eq_one b).mpr hb
      rw [hb', zpow_zero]
    let ϖ := Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)
    have hεϖ : ε ϖ = ζ := by
      change ζ ^ (T).ord (ϖ : K) = ζ
      have ho : (T).ord (ϖ : K) = 1 := (data_ord (F := K) hϖ ϖ).trans
        (Conductor.UnramifiedPrincipalSeries.ord_uniformizer hϖ)
      rw [ho, zpow_one]
    have hprim : IsPrimitiveRoot (ε ϖ : ℂ) r := hεϖ.symm ▸ hζ
    have hη (g : GeneralLinear (m + 1) K) : η g = ε (determinant g) := by
      change ζ ^ Conductor.UnramifiedPrincipalSeries.ord hϖ (determinant g) =
        ζ ^ (T).ord (determinant g : K)
      exact congrArg (ζ ^ ·) (data_ord (F := K) hϖ (determinant g)).symm
    let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    let : μG.IsMulRightInvariant := generalLinear_haar_rightInvariant K (m + 1) μG
    let D := twistedDistribution μG P hP A.toLinearMap
    refine parahoricOrderSliceTraceVanishing hπ hϖ ε hε hprim C
      (not_forall.mp hdiv) D (fun g f => ?_) a
    refine twistedDistribution_conjugation_of_measurePreserving μG P hP A.toLinearMap g
      ((measurePreserving_mul_right μG g⁻¹).comp (measurePreserving_mul_left μG g))
      (ε (determinant g) : ℂ) (fun x => ?_) f
    have hx := (Representation.IntertwiningMap.isIntertwining _ _ A g x).symm
    change P g (A.toLinearMap x) = A.toLinearMap ((η g : ℂ) • P g x) at hx
    calc
      _ = A.toLinearMap ((η g : ℂ) • P g x) := hx
      _ = (η g : ℂ) • A.toLinearMap (P g x) := map_smul A.toLinearMap _ _
      _ = _ := congrArg (fun z : ℂˣ => (z : ℂ) • A.toLinearMap (P g x)) (hη g)

end Langlands.BaseChange
