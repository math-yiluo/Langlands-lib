import Langlands.Covering.KazhdanPatterson.KPTraceRestrictedOrbit
import Langlands.Covering.KazhdanPatterson.DeterminantPadding

/-! # Restriction to unit determinants away from selected places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global Filter
open GeneralLinear (determinant)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (S : Finset (FinitePlace K))
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "E" => kpAdelicGLEval r
local notation "T" => kpSelectedCoverPlaces S
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)

/-- The determinant belongs to the local group of integral units. -/
def kpTraceUnitDetAt (w : V) (x : (L) w) : Prop :=
  determinant x ∈ (O w).toSubmonoid.units

/-- The determinant is a unit at every place outside the selected set. -/
def kpTraceUnitDet (x : G) : Prop := ∀ w ∉ T, kpTraceUnitDetAt w (E w x)

private theorem eventually_integral (x : G) : ∀ᶠ w in cofinite, E w x ∈ (I) w := by
  filter_upwards [((kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm x).eventually,
      eventually_adelicTameLinearLevel_eq (K := K) 1 r] with w hx hl
  rwa [kpNumberFieldAdelicLinearHomeomorph_symm_apply, hl] at hx

theorem kpTraceUnitDet_exists (x : G) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S ⊇ S₀, kpTraceUnitDet S x := by
  have hf := eventually_cofinite.mp (eventually_integral x)
  refine ⟨(hf.preimage Sum.inl_injective.injOn).toFinset, ?_⟩
  intro S hs w hw
  apply determinant_mem_unitSubgroup
  cases w with
  | inl v =>
    by_contra hn
    exact hw (Finset.inl_mem_disjSum.mpr (hs (Set.Finite.mem_toFinset _ |>.mpr hn)))
  | inr v => exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

variable {S} in
theorem kpTraceUnitDet.pow {x : G} (h : kpTraceUnitDet S x) (m : ℕ) : kpTraceUnitDet S (x ^ m) := by
  intro w hw
  unfold kpTraceUnitDetAt
  rw [map_pow, map_pow]
  exact Subgroup.pow_mem _ (h w hw) _

variable {S} in
theorem kpTraceUnitDet.conj {x : G} (h : kpTraceUnitDet S x) (a : G) :
    kpTraceUnitDet S (a⁻¹ * x * a) := by
  intro w hw
  unfold kpTraceUnitDetAt
  simp only [map_mul, map_inv]
  rw [mul_comm _ (determinant (E w x)),
    mul_assoc, inv_mul_cancel, mul_one]
  exact h w hw

private theorem cut_product (x : G) (f g : V → ℂ) (hs : ∀ w ∈ T, g w = f w)
    (ht : ∀ w ∉ T, g w = if kpTraceUnitDetAt w (E w x) then f w else 0)
    (hg : ∀ᶠ w in cofinite, g w = 1) :
    (if kpTraceUnitDet S x then ∏ᶠ w, f w else 0) = ∏ᶠ w, g w := by
  split
  · rename_i h
    apply finprod_congr
    intro w
    by_cases hw : w ∈ T
    · exact (hs w hw).symm
    · rw [ht w hw, ite_eq_left (h w hw)]
  · rename_i h
    unfold kpTraceUnitDet at h
    push Not at h
    obtain ⟨w, hw, hx⟩ := h
    exact (finprod_eq_zero g w ((ht w hw).trans (ite_eq_right hx)) (eventually_cofinite.mp hg)).symm

/-- Replace all unselected linear tests by integral indicators. -/
def kpTraceCutLinear (f : ∀ w : V, (L) w → ℂ) (w : V) (x : (L) w) : ℂ :=
  if w ∈ T then f w x else if x ∈ (I) w then 1 else 0

theorem kpTraceCutLinear_product (f : ∀ w : V, (L) w → ℂ)
    (hf : ∀ w ∉ T, ∀ b : (L) w, kpTraceUnitDetAt w b → f w b = if b ∈ (I) w then 1 else 0)
    (x : G) : (if kpTraceUnitDet S x then ∏ᶠ w, f w (E w x) else 0) =
      ∏ᶠ w, kpTraceCutLinear S f w (E w x) := by
  apply cut_product S x
  · exact fun _ hw => ite_eq_left hw
  · intro w hw
    rw [kpTraceCutLinear, ite_eq_right hw]
    split_ifs with h h' h'
    · rw [hf w hw _ h', ite_eq_left h]
    · exact (h' (determinant_mem_unitSubgroup _ h)).elim
    · rw [hf w hw _ h', ite_eq_right h]
    · rfl
  · have ht : ∀ᶠ v in cofinite, v ∉ T := eventually_cofinite.mpr (by simp)
    filter_upwards [ht, eventually_integral x] with w hw hx
    rw [kpTraceCutLinear, ite_eq_right hw, ite_eq_left hx]

variable {A : Type*} [CommGroup A] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)

/-- Replace all unselected covering tests by the inverse coefficient on integral lifts. -/
def kpTraceCutCover (ε : A →* ℂˣ) (u : ∀ w : V, (D.localCocycle w).Extension → ℂ) (w : V) (x : (D.localCocycle w).Extension) : ℂ :=
  if w ∈ T then u w x else kpTraceTailUnit D ε w x

theorem kpTraceCutCover_product (ε : A →* ℂˣ) (u : ∀ w : V, (D.localCocycle w).Extension → ℂ)
    (hu : ∀ w ∉ T, ∀ b : (D.localCocycle w).Extension, kpTraceUnitDetAt w b.right → u w b = kpTraceTailUnit D ε w b)
    (x : D.RestrictedLocalCovers) :
    (if kpTraceUnitDet S (p (D.coverMap x)) then ∏ᶠ w, u w (x w) else 0) =
      ∏ᶠ w, kpTraceCutCover S D ε u w (x w) := by
  apply cut_product S (p (D.coverMap x))
  · exact fun _ hw => ite_eq_left hw
  · intro w hw
    rw [kpTraceCutCover, ite_eq_right hw, kpAdelicGLEval_projection_coverMap]
    by_cases h : kpTraceUnitDetAt w (x w).right
    · rw [ite_eq_left h, hu w hw _ h]
    · have hn : (x w).right ∉ (I) w := fun hg => h (determinant_mem_unitSubgroup _ hg)
      rw [ite_eq_right h, kpTraceTailUnit, ite_eq_right hn]
  · have ht : ∀ᶠ v in cofinite, v ∉ T := eventually_cofinite.mpr (by simp)
    filter_upwards [ht, x.eventually, eventually_adelicTameLinearLevel_eq (K := K) n r] with w hw hx hl
    obtain ⟨hlf,hr⟩ := (D.mem_liftedLevel_iff _ _).mp hx
    rw [hl] at hr
    rw [kpTraceCutCover, ite_eq_right hw, kpTraceTailUnit, ite_eq_left hr, hlf, map_one, inv_one]
    rfl

/-- Removing the positive scalar does not affect the determinant cutoff. -/
theorem kpTraceUnitDet_projection (hr : r ≠ 0) (x : D.cocycle.Extension) :
    kpTraceUnitDet S (kpSplitCentreQuotientProjection D hr (q x)).val ↔ kpTraceUnitDet S (p x) := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  cases w with
  | inl v =>
    rw [kpSplitCentreQuotientProjection_eval_finite, kpNumberFieldAdelicProjection_apply,
      kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
  | inr v => exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

include D in
theorem kpTraceUnitDet_normalize (hr : r ≠ 0) (x : G) :
    kpTraceUnitDet S ((kpTraceNormSplit hr).symm x).2.val ↔ kpTraceUnitDet S x := by
  obtain ⟨y,rfl⟩ := kpNumberFieldAdelicProjection_surjective D x
  exact kpTraceUnitDet_projection S D hr y

end Langlands.KazhdanPatterson
