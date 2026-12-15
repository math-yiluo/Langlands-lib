import Langlands.Covering.KazhdanPatterson.KPTraceTensorUnit
import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages

/-! # The central averages of the two tail units as spherical coset functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear (scalar scalarCenterContinuousEquiv)
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel

section Unit
variable {Y : Type*} [Group Y] {U : Subgroup Y} {f : Y → ℂ}

/-- A function equal to one on the level and supported on its central translates. -/
def kpTraceCentralLevelUnit (U : Subgroup Y) (f : Y → ℂ) : Prop :=
  (∀ k ∈ U, f k = 1) ∧ ∀ x, f x ≠ 0 → ∃ z : Subgroup.center Y, z.val * x ∈ U

theorem kpTraceCentralLevelUnit.pullback (h : kpTraceCentralLevelUnit U f) {G : Type*} [Group G]
    (e : G ≃* Y) (V : Subgroup G) (he : ∀ g, e g ∈ U ↔ g ∈ V) :
    kpTraceCentralLevelUnit V (f ∘ e) := by
  refine ⟨fun k hk => h.1 _ ((he k).mpr hk), fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := h.2 (e x) hx
  refine ⟨Subgroup.centerCongr e.symm z, (he _).mp ?_⟩
  change e (e.symm z.val * x) ∈ U
  rwa [map_mul, MulEquiv.apply_symm_apply]

theorem kpTraceCentralLevelUnit.spherical (h : kpTraceCentralLevelUnit U f) {C : Type*} [Group C]
    (ζ : C →* Y) (e : C ≃* Subgroup.center Y) (he : ∀ z, (e z).val = ζ z)
    (ω : Subgroup.center Y →* ℂˣ) (χ : C →* ℂˣ) (hχ : ∀ z, ω (e z) = χ z)
    (heq : ∀ (z : Subgroup.center Y) x, f (z.val * x) = (ω z : ℂ)⁻¹ * f x) :
    IsSphericalCosetFunction U ζ χ 1 1 f := by
  constructor
  · intro a ha b hb z
    rw [mul_one, ← he z, Subgroup.mem_center_iff.mp (e z).property a,
      mul_assoc, heq, h.1 _ (U.mul_mem ha hb), hχ, mul_one, one_mul]
    rw [Units.val_inv_eq_inv_val]
  · intro x hx
    by_contra hn
    obtain ⟨z,hz⟩ := h.2 x hn
    refine hx ⟨1,U.one_mem,_,hz,e.symm z⁻¹,?_⟩
    rw [← he, MulEquiv.apply_symm_apply, Subgroup.coe_inv, one_mul, one_mul, inv_mul_cancel_left]

variable [MeasurableSpace (Subgroup.center Y)]

/-- A normalized central average in equivalent coordinates has the spherical
unit values for the transported central character. -/
theorem kpTraceCentralLevelUnit.spherical_average [MeasurableMul (Subgroup.center Y)]
    (μ : Measure (Subgroup.center Y)) [IsMulRightInvariant μ]
    (ω : Subgroup.center Y →* ℂˣ) (h : kpTraceCentralLevelUnit U (centerAverage μ ω f))
    {G : Type*} [Group G] (e : G ≃* Y) (V : Subgroup G) (he : ∀ g, e g ∈ U ↔ g ∈ V)
    (χ : Subgroup.center G →* ℂˣ) (hχ : ω.comp (Subgroup.centerCongr e).toMonoidHom = χ) :
    IsSphericalCosetFunction V (Subgroup.center G).subtype χ 1 1 (centerAverage μ ω f ∘ e) := by
  apply (h.pullback e V he).spherical _ (MulEquiv.refl _) (fun _ => rfl) χ χ (fun _ => rfl)
  intro z x
  rw [Function.comp_apply, map_mul, ← hχ]
  exact centerAverage_mul μ ω f (Subgroup.centerCongr e z) (e x)

private theorem unit_average (μ : Measure (Subgroup.center Y)) (ω : Subgroup.center Y →* ℂˣ)
    (hu : ∀ k ∈ U, centerAverage μ ω f k = f k)
    (hf : kpTraceCentralLevelUnit U f) : kpTraceCentralLevelUnit U (centerAverage μ ω f) := by
  refine ⟨fun k hk => (hu k hk).trans (hf.1 _ hk), fun x hx => ?_⟩
  by_contra hn
  apply hx
  unfold centerAverage
  have hz (z : Subgroup.center Y) : f (z.val * x) = 0 := by
    by_contra ht
    obtain ⟨a,ha⟩ := hf.2 _ ht
    exact hn ⟨a*z, by rwa [Subgroup.coe_mul,mul_assoc]⟩
  simp only [hz, zero_mul, integral_zero]

end Unit

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)

theorem kpTraceLinearTailUnit_level (hr : r ≠ 0) (w : V)
    [MeasurableSpace (Subgroup.center ((L) w))] (μ : Measure (Subgroup.center ((L) w)))
    (ω : Subgroup.center ((L) w) →* ℂˣ) (h : centerAverage μ ω (kpTraceLinearTailUnit w) 1 = 1) :
    kpTraceCentralLevelUnit ((I) w) (centerAverage μ ω (kpTraceLinearTailUnit w)) := by
  apply unit_average μ ω (fun k hk => kpTraceLinearTailUnit_average hr w μ ω h k
    (determinant_mem_unitSubgroup (O w) hk))
  refine ⟨fun k hk => ite_eq_left hk, fun x hx => ⟨1,?_⟩⟩
  rw [Subgroup.coe_one,one_mul]
  exact by_contra fun hn => hx (ite_eq_right hn)

variable {n : ℕ} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r

theorem kpTraceTailUnit_level (hr : r ≠ 0) (ε : A →* ℂˣ) (w : V)
    (hw : w ∈ kpNumberFieldTamePlaces (K := K) n)
    [MeasurableSpace (Subgroup.center (E w))] (μ : Measure (Subgroup.center (E w)))
    (ω : Subgroup.center (E w) →* ℂˣ) (h : centerAverage μ ω (kpTraceTailUnit D ε w) 1 = 1) :
    kpTraceCentralLevelUnit (D.liftedLevel w) (centerAverage μ ω (kpTraceTailUnit D ε w)) := by
  have he : J w = (I) w := ite_eq_left hw
  have hmem (k : E w) (hk : k ∈ D.liftedLevel w) : k.left = 1 ∧ k.right ∈ (I) w := by
    rw [D.mem_liftedLevel_iff,he] at hk
    exact hk
  apply unit_average μ ω (fun k hk => kpTraceTailUnit_average D hr ε w he μ ω h k
    (determinant_mem_unitSubgroup (O w) (hmem k hk).2))
  constructor
  · intro k hk
    obtain ⟨hl,hi⟩ := hmem k hk
    rw [kpTraceTailUnit, ite_eq_left hi, hl, map_one, inv_one, Units.val_one]
  · intro x hx
    have hi : x.right ∈ (I) w := by_contra fun hn => hx (ite_eq_right hn)
    refine ⟨(⟨inl (D.localCocycle w) x.left, (D.localCocycle w).inl_mem_center x.left⟩ :
      Subgroup.center (E w))⁻¹,?_⟩
    have heq : (inl (D.localCocycle w) x.left)⁻¹ * x = sectionMap (D.localCocycle w) x.right :=
      inv_mul_eq_iff_eq_mul.mpr (inl_mul_sectionMap _ x).symm
    change (inl (D.localCocycle w) x.left)⁻¹ * x ∈ D.liftedLevel w
    rw [heq,D.mem_liftedLevel_iff,he]
    exact ⟨rfl,hi⟩

end Langlands.KazhdanPatterson
