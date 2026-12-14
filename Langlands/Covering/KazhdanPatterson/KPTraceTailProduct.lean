import Langlands.Covering.KazhdanPatterson.KPTraceTailUnit
import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedIntegral

/-! # The common complementary factor of restricted orbital products -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Global KTheory BaseChange JacquetLanglands
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*} [CommGroup A]
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "X" => RationalGL K r
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (O w)
local notation "B" => fun w => baseChange K (F w) r
local notation "p" => kpNumberFieldAdelicProjection D
local notation "G" => AdelicGL K r
local notation "E" => kpAdelicGLEval r
local notation "R" => AdelicGL.rational K r
variable (S : Finset (FinitePlace K))
local notation "T" => kpSelectedCoverPlaces S

/-- The characteristic function of integrality at the unselected places. -/
def kpTraceTailIndicator (a : G) : ℂ :=
  if ∀ w ∉ T, E w a ∈ (I) w then 1 else 0

theorem kpTraceTailIndicator_congr (a b : G)
    (h : ∀ w ∉ T, E w a = E w b) : kpTraceTailIndicator S a = kpTraceTailIndicator S b := by
  unfold kpTraceTailIndicator
  congr 1
  exact propext (forall_congr' fun w => forall_congr' fun hw => by rw [h w hw])

/-- Split a restricted product, allowing zeros both inside and outside the selected set. -/
theorem kpTraceTailProduct_eq (a : G) (f : V → ℂ)
    (h : ∀ w ∉ T, f w = if E w a ∈ (I) w then 1 else 0) :
    (∏ᶠ w, f w) = (∏ w ∈ T, f w) * kpTraceTailIndicator S a := by
  unfold kpTraceTailIndicator
  split
  · rename_i ha
    rw [mul_one]
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    by_contra hn
    exact hw ((h w hn).trans (ite_eq_left (ha w hn)))
  · rename_i ha
    push Not at ha
    obtain ⟨w, hw, hw'⟩ := ha
    rw [mul_zero]
    refine finprod_eq_zero f w ((h w hw).trans (ite_eq_right hw')) ?_
    apply eventually_cofinite.mp
    have ht : ∀ᶠ v in cofinite, v ∉ T := eventually_cofinite.mpr (by simp)
    filter_upwards [ht, ((kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm a).eventually,
        eventually_adelicTameLinearLevel_eq (K := K) 1 r] with v hv hg hl
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply, hl] at hg
    exact (h v hv).trans (ite_eq_left hg)

/-- The common unit identity outside the selected places, uniformly in the local conjugator. -/
def kpTraceTailAgreement (ε : A →* ℂˣ) (x : X) (z : D.RestrictedLocalCovers) : Prop :=
  ∀ w ∉ T, ∀ g : (D.localCocycle w).Extension,
    kpTraceTailUnit D ε w (g⁻¹ * z w * g) =
      if g.right⁻¹ * (B) w x * g.right ∈ (I) w then 1 else 0

theorem kpTraceTailAgreement_exists (hA : ∀ a : A, a ^ n = 1) (ε : A →* ℂˣ)
    {x : X} (hx : IsRegularSemisimple (x ^ n)) (z : D.RestrictedLocalCovers)
    (hz : p (D.coverMap z) = R (x ^ n)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S ⊇ S₀, kpTraceTailAgreement D S ε x z := by
  have hf := eventually_cofinite.mp (kpTraceTailUnit_eventually D hA ε hx z hz)
  refine ⟨(hf.preimage Sum.inl_injective.injOn).toFinset, ?_⟩
  intro S hs w hw
  cases w with
  | inl v =>
    by_contra hn
    exact hw (Finset.inl_mem_disjSum.mpr (hs (Set.Finite.mem_toFinset _ |>.mpr hn)))
  | inr v => exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim

/-- The restricted covering product has the linear complementary factor on the orbit of `x`. -/
theorem kpTraceTailAgreement.product {ε : A →* ℂˣ} {x : X} {z : D.RestrictedLocalCovers}
    (ht : kpTraceTailAgreement D S ε x z) (g : D.RestrictedLocalCovers) (a : G)
    (ha : p (D.coverMap g) = a) (f : V → ℂ)
    (hf : ∀ w ∉ T, f w = kpTraceTailUnit D ε w ((g w)⁻¹ * z w * g w)) :
    (∏ᶠ w, f w) = (∏ w ∈ T, f w) * kpTraceTailIndicator S (a⁻¹ * R x * a) := by
  apply kpTraceTailProduct_eq
  intro w hw
  rw [hf w hw, ht w hw, map_mul, map_mul, map_inv, kpAdelicGLEval_rational, ← ha,
    kpAdelicGLEval_projection_coverMap]
  rfl

end Langlands.KazhdanPatterson
