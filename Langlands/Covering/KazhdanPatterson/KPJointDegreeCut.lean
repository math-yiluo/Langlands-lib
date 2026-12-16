import Langlands.Covering.KazhdanPatterson.KPTraceCartanLetter

/-! # Restricting a spherical Hecke word to a determinant class -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Hecke Hecke.TestFunction Hecke.HeckeAlgebra.Corner Set
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical ComplexConjugate
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Word
variable {A Y : Type*} [CommGroup A] [Group Y] (d : Y →* A)

/-- Retain a single fibre of a multiplicative degree map. -/
def kpJointDegreeCut (a : A) (f : Y → ℂ) (y : Y) : ℂ := if d y = a then f y else 0

theorem kpJointDegreeCut.insertWord {W : Type*} {X : W → Type*} [∀ w, MeasurableSpace (X w)]
    (μ : ∀ w, Measure (X w)) (j : ∀ w, X w → Y) (b : ∀ w, X w → ℂ)
    (s : W → A) (hs : ∀ w x, b w x ≠ 0 → d (j w x) = s w) (l : List W) (f : Y → ℂ) :
    kpTraceInsertWord μ j b l (kpJointDegreeCut d 1 f) =
      kpJointDegreeCut d (l.map s).prod (kpTraceInsertWord μ j b l f) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change kpTraceInsert (μ w) (j w) (b w) (kpTraceInsertWord μ j b l (kpJointDegreeCut d 1 f)) = _
    rw [ih, List.map_cons, List.prod_cons]
    funext y
    let k := kpTraceInsertWord μ j b l f
    change (∫ x, b w x * kpJointDegreeCut d (l.map s).prod k ((j w x)⁻¹ * y) ∂μ w) =
      if d y = s w * (l.map s).prod then kpTraceInsert (μ w) (j w) (b w) k y else 0
    split_ifs with h
    · apply integral_congr_ae
      filter_upwards with x
      by_cases h0 : b w x = 0
      · rw [h0, zero_mul, zero_mul]
      rw [kpJointDegreeCut, map_mul, map_inv, hs _ _ h0, h, inv_mul_cancel_left, ite_eq_left rfl]
    · refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
      filter_upwards with x
      by_cases h0 : b w x = 0
      · rw [h0, zero_mul]
      rw [kpJointDegreeCut, map_mul, map_inv, hs _ _ h0, ite_eq_right (mt inv_mul_eq_iff_eq_mul.mp h), mul_zero]

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {U : OpenSubgroup X} {hU : IsCompact (U : Set X)} {μ : Measure X} [μ.IsHaarMeasure]

theorem kpTraceCornerLetter.degree (e : X →* Y) (hU' : ∀ x ∈ U, d (e x) = 1)
    (g : X) (b : Bool) {c : ℂ} (hc : conj c = c) (x : X)
    (hx : kpTraceCornerLetter (c • HeckeAlgebra.Corner.doubleCoset U hU μ g) b x ≠ 0) :
    d (e x) = if b then (d (e g))⁻¹ else d (e g) := by
  rw [kpTraceCornerLetter.doubleCoset_apply g b hc] at hx
  dsimp only at hx
  erw [HeckeAlgebra.Corner.doubleCoset_apply] at hx
  have hm : x ∈ doubleCosetSet U (if b then g⁻¹ else g) := by
    by_contra hn
    rw [indicator_of_notMem hn, mul_zero] at hx
    exact hx (mul_zero c)
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_doubleCosetSet ..).mp hm
  rw [map_mul, map_mul, map_mul, map_mul, hU' u hu, hU' v hv, one_mul, mul_one,
    apply_ite e, map_inv, apply_ite d, map_inv]

private theorem degree_conj (x g : Y) : d (g⁻¹ * x * g) = d x := by
  rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

private theorem pow_div_eq {a b : A} {n : ℕ} (h : a ^ n = b ^ n) : (a / b) ^ n = 1 := by
  rw [div_pow, h, div_self']

end Word

variable {F : Type} [Field F] [ValuativeRel F] {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "A" => Fˣ ⧸ FML.unitGroup F
local notation "d" => kpTraceDeterminantDegree F r

theorem kpTraceDeterminantDegree.pow_injective (hn : n ≠ 0) :
    Function.Injective (fun a : A => a ^ n) := by
  intro a b hab
  change a ^ n = b ^ n at hab
  have h : (a / b) ^ n = 1 := pow_div_eq («A» := A) (a := a) (b := b) hab
  suffices ∀ z : A, z ^ n = 1 → z = 1 from div_eq_one.mp (this _ h)
  intro z
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (FML.unitGroup F) z
  rw [← map_pow]
  exact fun hx => (QuotientGroup.eq_one_iff x).mpr
    (mem_unitGroup_of_pow_mem hn ((QuotientGroup.eq_one_iff (x ^ n)).mp hx))

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem KPHeckeIntegralIdentity.degreeCut (hn : n ≠ 0) {σ : CentralTwoCocycle G (rootsOfUnity n F)}
    {f : G → ℂ} {u : σ.Extension → ℂ} {x : G} {y : σ.Extension} (hy : projection σ y = x ^ n)
    (h : KPHeckeIntegralIdentity σ f u x y) (a : A) :
    KPHeckeIntegralIdentity σ (kpJointDegreeCut d a f)
      (kpJointDegreeCut ((d).comp (projection σ)) (a ^ n) u) x y := by
  intro ν hr hi
  have ho : TraceFormula.orbitalIntegral x ν (kpJointDegreeCut d a f) =
      if d x = a then TraceFormula.orbitalIntegral x ν f else 0 := by
    have he (g : G) : d (g⁻¹ * x * g) = d x := by
      exact degree_conj («A» := A) d x g
    split_ifs with hx
    · apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h g =>
        change kpJointDegreeCut d a f (g⁻¹ * x * g) = f (g⁻¹ * x * g)
        rw [kpJointDegreeCut, he, ite_eq_left hx]
    · refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h g =>
        change kpJointDegreeCut d a f (g⁻¹ * x * g) = 0
        rw [kpJointDegreeCut, he, ite_eq_right hx]
  have ht : coverOrbitalIntegral σ x y ν (kpJointDegreeCut ((d).comp (projection σ)) (a ^ n) u) =
      if d x = a then coverOrbitalIntegral σ x y ν u else 0 := by
    have he (g : σ.Extension) : ((d).comp (projection σ)) (g⁻¹ * y * g) = a ^ n ↔ d x = a := by
      rw [degree_conj («A» := A) ((d).comp (projection σ)) y g,
        MonoidHom.comp_apply, hy, map_pow]
      exact (kpTraceDeterminantDegree.pow_injective hn).eq_iff
    split_ifs with hx
    · apply integral_congr_ae
      filter_upwards with q
      rw [kpJointDegreeCut, ite_eq_left ((he _).mpr hx)]
    · refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
      filter_upwards with q
      rw [kpJointDegreeCut, ite_eq_right (mt (he _).mp hx)]
  rw [ho, ht]
  split
  · exact h ν hr hi
  · rw [mul_zero, mul_zero]

end Langlands.KazhdanPatterson
