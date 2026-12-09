import Langlands.Covering.BorelBruhatCosets
import Langlands.Covering.KazhdanPatterson.KPIwahoriLongestCell
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalKernelEvaluation
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceSplittingProof
import Langlands.Covering.KazhdanPatterson.KPUnipotentLocalFamily

/-! # The longest-cell section and its local Jacquet integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory NumberField _root_.MeasureTheory
open Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1) (v : NumberFieldPlace K)

local notation "E" => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "F" => placeCompletion K v
local notation "Q" => kpLocalTorusPreimage D v
local notation "U" => kpLocalLiftedUnipotent D hA v
local notation "L" => D.liftedLevel v
local notation "L₀" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r v
local notation "q" => projection (D.localCocycle v)
local notation "w₀" => sectionMap (D.localCocycle v)
  (GroupScheme.GeneralLinear.permGL F (Fin.revPerm (n := r)))

variable (H I : Subgroup (D.localCocycle v).Extension) (χ : H →* ℂˣ)

private def kpLocalLongestCellSupport (g : E) : Prop :=
  ∃ (m : H) (u : U) (k : I), g = m.val * u.val * w₀⁻¹ * k.val

/-- The section supported on `H Ñ w̃₀⁻¹ I`, with value `χ(m)` at `m u w̃₀⁻¹ k`. It is
the restriction of the normalized spherical vector to this cell, extended by zero. -/
def kpLocalLongestCellSection (g : E) : ℂ := by
  classical
  exact if kpLocalLongestCellSupport D hA v H I g then kpLocalSphericalVector D hA v H χ g else 0

variable {H I} {χ}

omit [NeZero n] in
private theorem longLift_mem_level (hv : v ∈ kpNumberFieldTamePlaces n) :
    w₀ ∈ L :=
  (D.mem_liftedLevel_iff _ _).mpr ⟨rfl, permGL_mem_adelicTameLinearLevel hv⟩

private theorem kpLocalLongestCellSection_apply
    (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q) (hI : I ≤ L)
    (hχ : ∀ m : H, m.val ∈ L → χ m = 1) (m : H) (u : U) (k : I) :
    kpLocalLongestCellSection D hA v H I χ ((m : E) * (u : E) * w₀⁻¹ * (k : E)) = (χ m : ℂ) := by
  rw [kpLocalLongestCellSection, ite_eq_left (show kpLocalLongestCellSupport D hA v H I
    ((m : E) * (u : E) * w₀⁻¹ * (k : E)) from ⟨m, u, k, rfl⟩), mul_assoc ((m : E) * (u : E))]
  exact kpLocalSphericalVector_apply D hA v χ hv hH hχ m u
    ⟨w₀⁻¹ * k, mul_mem (inv_mem (longLift_mem_level D v hv)) (hI k.property)⟩

private theorem mul_mem_longestCellSupport
    (hH : H ≤ Q) (m : H) (u : U) (k : I) {g : E}
    (hg : kpLocalLongestCellSupport D hA v H I g) :
    kpLocalLongestCellSupport D hA v H I ((m : E) * (u : E) * g * (k : E)) := by
  obtain ⟨m₀, u₀, k₀, rfl⟩ := hg
  let z : U := ⟨(m₀ : E)⁻¹ * (u : E) * (m₀ : E), by
    simpa only [inv_inv] using
      conj_mem_kpLocalLiftedUnipotent D hA v (inv_mem (hH m₀.property)) u.property⟩
  refine ⟨m * m₀, z * u₀, k₀ * k, ?_⟩
  simp only [Subgroup.coe_mul, z]
  group

private theorem longestCellSupport_mul_iff
    (hH : H ≤ Q) (m : H) (u : U) (k : I) (g : E) :
    kpLocalLongestCellSupport D hA v H I ((m : E) * (u : E) * g * (k : E)) ↔
      kpLocalLongestCellSupport D hA v H I g := by
  refine ⟨fun hg => ?_, mul_mem_longestCellSupport D hA v hH m u k⟩
  let z : U := ⟨(m : E) * (u : E)⁻¹ * (m : E)⁻¹,
    conj_mem_kpLocalLiftedUnipotent D hA v (hH m.property) (inv_mem u.property)⟩
  have h := mul_mem_longestCellSupport D hA v hH m⁻¹ z k⁻¹ hg
  convert h using 1
  simp only [Subgroup.coe_inv, z]
  group

/-- The longest-cell section has the inducing law and is fixed by the right action
of `I`. For an open `I` this places it in smooth induction. -/
theorem kpLocalLongestCellSection_mul
    (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q) (hI : I ≤ L)
    (hχ : ∀ m : H, m.val ∈ L → χ m = 1) (m : H) (u : U) (k : I) (g : E) :
    kpLocalLongestCellSection D hA v H I χ ((m : E) * (u : E) * g * (k : E)) =
      (χ m : ℂ) * kpLocalLongestCellSection D hA v H I χ g := by
  classical
  simp only [kpLocalLongestCellSection, longestCellSupport_mul_iff D hA v hH m u k g]
  split_ifs
  · exact kpLocalSphericalVector_mul D hA v χ hv hH hχ m u ⟨k, hI k.property⟩ g
  · rw [mul_zero]

theorem kpLocalLongestCellSection_mem_kpLocalInducedFunctions
    [TopologicalSpace E] (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q) (hI : I ≤ L)
    (hχ : ∀ m : H, m.val ∈ L → χ m = 1) (hopen : IsOpen (I : Set E)) :
    kpLocalLongestCellSection D hA v H I χ ∈ kpLocalInducedFunctions D hA v H χ := by
  constructor
  · intro m u g hu
    simpa only [Subgroup.coe_one, mul_one] using
      kpLocalLongestCellSection_mul D hA v hv hH hI hχ m ⟨u, hu⟩ 1 g
  · refine ⟨I, hopen, fun g k hk => ?_⟩
    simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
      kpLocalLongestCellSection_mul D hA v hv hH hI hχ 1 1 ⟨k, hk⟩ g

omit [NeZero n] in
private theorem projection_mem_upperTriangular_of_mem_torus (x : Q) :
    q x ∈ upperTriangularSubgroup r F := by
  obtain ⟨d, hd⟩ := x.property
  rw [← hd]
  exact diagonalUnits_mem_upperTriangular r d

private theorem projection_mem_upperUnipotent_of_mem_lifted (x : U) :
    q x ∈ upperUnipotent r F := by
  obtain ⟨u, hu⟩ := x.property
  rw [← hu, projection_kpLocalUpperUnipotentLift]
  exact u.property

omit [NeZero n] in
private theorem projection_longLift :
    q w₀ = weylLong r F := by
  change GroupScheme.GeneralLinear.permGL F Fin.revPerm = weylLong r F
  exact permGL_eq_permutation Fin.revPerm

/-- On `u w̃₀⁻¹ Ñ`, the longest-cell section is supported exactly where `u`
lies in `H` and the unipotent matrix is integral. -/
private theorem longestCellSupport_torus_iff
    (hH : H ≤ Q) (hHT : Q ⊓ L ≤ H) (hI : I ≤ L) (hv : v ∈ kpNumberFieldTamePlaces n)
    (hfactor : ∀ k : I, ∃ l ∈ lowerTriangularSubgroup r F, ∃ x ∈ upperUnipotent r F,
      x ∈ L₀ ∧ q k = l * x)
    (hint : ∀ x : upperUnipotent r F, x.val ∈ L₀ → kpLocalUpperUnipotentLift D hA v x ∈ I)
    (u : Q) (x : upperUnipotent r F) :
    kpLocalLongestCellSupport D hA v H I (u.val * w₀⁻¹ * kpLocalUpperUnipotentLift D hA v x) ↔
      u.val ∈ H ∧ x.val ∈ L₀ := by
  constructor
  · rintro ⟨m, z, k, h⟩
    let b := (z : E)⁻¹ * (m : E)⁻¹ * (u : E)
    let y := kpLocalUpperUnipotentLift D hA v x
    have hsplit : (k : E) = w₀ * b * w₀⁻¹ * y := by
      change (u : E) * w₀⁻¹ * y = (m : E) * (z : E) * w₀⁻¹ * (k : E) at h
      calc
        (k : E) = w₀ * (z : E)⁻¹ * (m : E)⁻¹ *
          ((m : E) * (z : E) * w₀⁻¹ * (k : E)) := by group
        _ = w₀ * b * w₀⁻¹ * y := by rw [← h]; dsimp [b]; group
    have hp : q k = q (w₀ * b * w₀⁻¹) * x.val := by
      rw [hsplit, map_mul, projection_kpLocalUpperUnipotentLift]
    have ht : (m : E)⁻¹ * u ∈ Q := mul_mem (inv_mem (hH m.property)) u.property
    have hb : q b ∈ upperTriangularSubgroup r F := by
      change q ((z : E)⁻¹ * (m : E)⁻¹ * (u : E)) ∈ upperTriangularSubgroup r F
      rw [mul_assoc, map_mul, map_inv]
      exact mul_mem (inv_mem (projection_mem_upperUnipotent_of_mem_lifted D hA v z).1)
        (projection_mem_upperTriangular_of_mem_torus D v ⟨_, ht⟩)
    have hlower : q (w₀ * b * w₀⁻¹) ∈ lowerTriangularSubgroup r F := by
      rw [map_mul, map_mul, map_inv, projection_longLift D v]
      exact weylLong_mul_mem_lowerTriangular_of_mem_upperTriangular hb
    obtain ⟨l, hl, x', hx', hxi, he⟩ := hfactor k
    have hxx := upperUnipotent_factor_eq_of_lowerTriangular_mul_eq hlower hl
      x.property hx' (hp.symm.trans he)
    have hx : x.val ∈ L₀ := by rwa [hxx]
    have hy : y ∈ L := hI (hint x hx)
    have hw := longLift_mem_level D v hv
    have hkc : (k : E) * y⁻¹ = w₀ * b * w₀⁻¹ := by rw [hsplit, mul_inv_cancel_right]
    have hbL' : w₀ * b * w₀⁻¹ ∈ L := by
      rw [← hkc]
      exact mul_mem (hI k.property) (inv_mem hy)
    have hbL : b ∈ L := by
      have hh := mul_mem (mul_mem (inv_mem hw) hbL') hw
      have heq : w₀⁻¹ * (w₀ * b * w₀⁻¹) * w₀ = b := by group
      rwa [heq] at hh
    let t : E := (m : E)⁻¹ * (u : E)
    have hz : t⁻¹ * (z : E)⁻¹ * t ∈ U := by
      simpa only [inv_inv] using conj_mem_kpLocalLiftedUnipotent D hA v
        (inv_mem ht) (inv_mem z.property)
    have htz : t * (t⁻¹ * (z : E)⁻¹ * t) ∈ L := by
      rw [← mul_assoc t, mul_inv_cancel_left]
      exact mul_assoc (z : E)⁻¹ (m : E)⁻¹ u ▸ hbL
    have htL := kpLocalTorus_mem_liftedLevel_of_mul D hA v hv ht hz htz
    have htu : (m : E) * t ∈ H := mul_mem m.property (hHT ⟨ht, htL⟩)
    change (m : E) * ((m : E)⁻¹ * u) ∈ H at htu
    rw [mul_inv_cancel_left] at htu
    exact ⟨htu, hx⟩
  · rintro ⟨hu, hx⟩
    exact ⟨⟨u, hu⟩, 1, ⟨_, hint x hx⟩, by rw [Subgroup.coe_one, mul_one]⟩

section Integral

local notation "O" => kpNumberFieldIntegralRings v
local notation "W" => permutationInversions r (Fin.revPerm (n := r))⁻¹
local notation:max "nY" Y:max =>
  kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y)
local notation:max "phase" ψ:max Y:max =>
  ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)

omit [NeZero n] in
private theorem inversionUnipotent_mem_level_iff (hv : v ∈ kpNumberFieldTamePlaces n)
    (Y : W → F) : (weylInversionUnipotent Fin.revPerm Y).val ∈ L₀ ↔ ∀ i, Y i ∈ O := by
  rw [adelicTameLinearLevel, ite_eq_left hv, upperUnipotent_val_mem_integralSubgroup_iff]
  constructor
  · intro h i
    have hij := (Finset.mem_filter.mp i.property).2.1
    simpa only [weylInversionUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij),
      zero_add, weylInversionMatrix_apply_coe] using h i.val.1 i.val.2 hij
  · intro h i j hij
    rw [weylInversionUnipotent_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add]
    unfold weylInversionMatrix
    rw [Matrix.of_apply]
    split_ifs with hq
    · exact h ⟨_, hq⟩
    · exact zero_mem _

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

local notation:max "μN" μ:max => Measure.pi (fun _ : W => μ)

/-- For the Haar normalization giving integral matrices volume one, the long
intertwining integral of the longest-cell section is one at the identity.
Its Jacquet integral on the torus equals the inducing character on `H` and
vanishes off `H`, provided the additive character is trivial on the integers. -/
theorem kpLocalLongestCellSection_integral_values
    (hv : v ∈ kpNumberFieldTamePlaces n) (hH : H ≤ Q) (hHT : Q ⊓ L ≤ H) (hI : I ≤ L)
    (hχ : ∀ m : H, m.val ∈ L → χ m = 1)
    (hfactor : ∀ k : I, ∃ l ∈ lowerTriangularSubgroup r F, ∃ x ∈ upperUnipotent r F,
      x ∈ L₀ ∧ q k = l * x)
    (hint : ∀ x : upperUnipotent r F, x.val ∈ L₀ → kpLocalUpperUnipotentLift D hA v x ∈ I)
    (μ : Measure F) [SigmaFinite μ] (hμ : μ (O : Set F) = 1)
    (ψ : AddChar F Circle) (hψ : ∀ x ∈ O, ψ x = 1) :
    let e := kpLocalLongestCellSection D hA v H I χ
    kpLocalLongIntertwiningIntegral D hA v μ e 1 = 1 ∧
      (∀ u : Q, Integrable (fun Y : W → F => e (u.val * w₀⁻¹ * nY Y) * phase ψ Y) (μN μ)) ∧
      (∀ (u : Q) (hu : u.val ∈ H),
        kpLocalJacquetIntegral D hA v μ ψ e u.val = (χ ⟨u.val, hu⟩ : ℂ)) ∧
      (∀ (u : Q), u.val ∉ H → kpLocalJacquetIntegral D hA v μ ψ e u.val = 0) := by
  classical
  let e := kpLocalLongestCellSection D hA v H I χ
  let B : Set (W → F) := Set.univ.pi (fun _ => (O : Set F))
  let a (u : Q) : ℂ := if h : u.val ∈ H then (χ ⟨u.val, h⟩ : ℂ) else 0
  have hB : ∀ Y : W → F, Y ∈ B ↔ (weylInversionUnipotent Fin.revPerm Y).val ∈ L₀ := by
    intro Y
    rw [inversionUnipotent_mem_level_iff v hv, show Y ∈ B ↔ ∀ i, Y i ∈ O by simp [B]]
  have hBmeas : MeasurableSet B :=
    MeasurableSet.univ_pi (fun _ => (isOpen_kpNumberFieldIntegralRings v).measurableSet)
  have hBμ : (μN μ) B = 1 := by
    change (μN μ) (Set.univ.pi (fun _ => (O : Set F))) = 1
    rw [Measure.pi_pi]
    simp only [hμ, Finset.prod_const_one]
  have hval (u : Q) : (fun Y : W → F => e (u.val * w₀⁻¹ * nY Y)) =
      B.indicator (fun _ => a u) := by
    funext Y
    have hs := longestCellSupport_torus_iff D hA v hH hHT hI hv hfactor hint u
      (weylInversionUnipotent Fin.revPerm Y)
    by_cases h : u.val ∈ H ∧ Y ∈ B
    · simp only [Set.indicator_of_mem h.2, a, dite_eq_left h.1]
      have he := kpLocalLongestCellSection_apply D hA v hv hH hI hχ ⟨u.val, h.1⟩
        1 ⟨nY Y, hint _ ((hB Y).mp h.2)⟩
      simpa only [Subgroup.coe_one, mul_one] using he
    · have hnot : ¬ kpLocalLongestCellSupport D hA v H I (u.val * w₀⁻¹ * nY Y) := by
        rw [hs, ← hB Y]
        exact h
      change kpLocalLongestCellSection D hA v H I χ _ = _
      rw [kpLocalLongestCellSection, ite_eq_right hnot]
      by_cases hY : Y ∈ B
      · simp only [Set.indicator_of_mem hY, a, dite_eq_right (fun hu => h ⟨hu, hY⟩)]
      · rw [Set.indicator_of_notMem hY]
  have hJ (u : Q) : (fun Y : W → F => e (u.val * w₀⁻¹ * nY Y) * phase ψ Y) =
      B.indicator (fun _ => a u) := by
    funext Y
    rw [show e (u.val * w₀⁻¹ * nY Y) = _ from congrFun (hval u) Y]
    by_cases hY : Y ∈ B
    · have hcoord : ∀ i, Y i ∈ O := (inversionUnipotent_mem_level_iff v hv Y).mp
        ((hB Y).mp hY)
      rw [Set.indicator_of_mem hY, hψ _ (neg_mem (simpleRootEntrySum_weylInversionMatrix_mem
        O Fin.revPerm Y hcoord)), Circle.coe_one, mul_one]
    · rw [Set.indicator_of_notMem hY, zero_mul]
  have hmass (c : ℂ) : ∫ Y, B.indicator (fun _ => c) Y ∂μN μ = c := by
    rw [integral_indicator_const _ hBmeas, measureReal_def, hBμ, ENNReal.toReal_one, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (∫ Y : W → F, e (w₀⁻¹ * nY Y * 1) ∂μN μ) = 1
    have h₁ := hval (1 : Q)
    simp only [Subgroup.coe_one, one_mul] at h₁
    simp only [mul_one]
    rw [h₁, hmass]
    simp only [a, dite_eq_left (show (1 : Q).val ∈ H from H.one_mem)]
    exact congrArg Units.val (map_one χ)
  · intro u
    rw [hJ u]
    exact (integrableOn_const (by rw [hBμ]; exact ENNReal.one_ne_top)).integrable_indicator hBmeas
  · intro u hu
    unfold kpLocalJacquetIntegral
    rw [hJ u, hmass]
    exact dite_eq_left hu
  · intro u hu
    unfold kpLocalJacquetIntegral
    rw [hJ u, hmass]
    exact dite_eq_right hu

end Integral

end Langlands.KazhdanPatterson
