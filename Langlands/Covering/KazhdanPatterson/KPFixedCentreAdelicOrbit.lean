import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitTail
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit

/-! # Selected local orbits on determinant norm one -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Global TraceFormula BaseChange JacquetLanglands KTheory NumberField IsDedekindDomain
open AdelicBlockDeterminantCharacter MeasureTheory QuotientIntegration
open scoped Classical
open private normalize scalarSection scalarSection_commute continuous_normalize
  from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
set_option quotPrecheck false
set_option maxHeartbeats 850000
open scoped RestrictedProduct
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun v : V => GeneralLinear r (KTheory.placeCompletion K v)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "Ψ" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r
local notation "U" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces 1) r
local notation "E" => kpAdelicGLEval r

variable (S : Finset (KTheory.NumberFieldPlace K)) (hr : r ≠ 0)

/-- Insert all selected local matrices, with identity elsewhere. -/
def kpOrbitInsert : (∀ i : S, GeneralLinear r (KTheory.placeCompletion K i.val)) →ₜ* AdelicGL K r := by
  let f : (∀ i : S, L i.val) → Πʳ v : V, [L v, U v]_[Filter.principal (S : Set V)ᶜ] :=
    fun g => ⟨fun v => if h : v ∈ S then g ⟨v,h⟩ else 1, fun v hv => by
      have h : v ∉ S := hv
      simp [h]⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro v
    change Continuous (fun g : ∀ i : S, L i.val => if h : v ∈ S then g ⟨v,h⟩ else (1 : L v))
    by_cases h : v ∈ S
    · simpa [h] using (continuous_apply (A := fun i : S => L i.val) ⟨v,h⟩)
    · simp [h, continuous_const]
  have hS : Filter.cofinite ≤ Filter.principal (S : Set V)ᶜ := by simp
  refine ⟨⟨⟨fun g => Ψ (RestrictedProduct.inclusion _ _ hS (f g)), ?_⟩, ?_⟩,
    (Ψ).continuous.comp ((RestrictedProduct.continuous_inclusion hS).comp hf)⟩
  · apply kpAdelicGL_ext
    intro v
    rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph, map_one]
    change (if h : v ∈ S then (1 : ∀ i : S, L i.val) ⟨v,h⟩ else (1 : L v)) = 1
    split <;> rfl
  · intro g k
    apply kpAdelicGL_ext
    intro v
    rw [map_mul]
    simp only [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    change (if h : v ∈ S then (g * k) ⟨v,h⟩ else (1 : L v)) =
      (if h : v ∈ S then g ⟨v,h⟩ else (1 : L v)) * (if h : v ∈ S then k ⟨v,h⟩ else (1 : L v))
    split <;> simp

theorem kpOrbitInsert_eval (g : ∀ i : S, L i.val) (v : V) :
    E v (kpOrbitInsert (K := K) (r := r) S g) = if h : v ∈ S then g ⟨v,h⟩ else 1 := by
  unfold kpOrbitInsert
  apply kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph

/-- Evaluate at a finite or infinite place. -/
def kpOrbitEval (v : V) : AdelicGL.determinantNormOne K r →ₜ* GeneralLinear r (KTheory.placeCompletion K v) where
  toMonoidHom := (E v).comp (G).subtype
  continuous_toFun := by
    have he : Continuous (E v) := by
      have hc := (RestrictedProduct.continuous_eval v).comp (Ψ).symm.continuous
      exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g
    exact he.comp continuous_subtype_val

/-- Remove the split scalar. -/
def kpOrbitNormalize (hr : r ≠ 0) : AdelicGL K r →ₜ* G :=
  ⟨normalize hr, continuous_normalize hr⟩

local notation "N" => kpOrbitNormalize (K := K) hr
local notation "P" => kpOrbitEval (K := K) (r := r)
local notation "J" => (N).comp (kpOrbitInsert (K := K) (r := r) S)

private theorem normalize_eval (x : AdelicGL K r) (v : V) :
    P v (N x) = E v ((scalarSection (determinantNorm K r x))⁻¹ * x) := rfl

private theorem normalize_central (x : AdelicGL K r) (v : V) (y : L v) :
    Commute (P v (N x) * (E v x)⁻¹) y := by
  let g := Ψ (RestrictedProduct.mulSingle U v y)
  have hg : E v g = y := by
    rw [show g = Ψ (RestrictedProduct.mulSingle U v y) from rfl, kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    exact Pi.mulSingle_eq_same (M := L) v y
  rw [normalize_eval, map_mul, mul_inv_cancel_right, ← hg]
  exact (scalarSection_commute (determinantNorm K r x) g).inv_left.map (E v)

variable (δ : AdelicGL.determinantNormOne K r)
local notation "A" => twistedCentralizer (MonoidHom.id G) δ
local notation "H" => fun i : S => glCentralizer (P i.val δ)
local notation "I" => kpOrbitInsert (K := K) (r := r) S

theorem kpOrbitEval_centralizer (a : G) (ha : a ∈ A) (v : V) :
    P v a ∈ glCentralizer (P v δ) := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at ha
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  exact (show Commute a δ from ha).map (P v)

private theorem insert_centralizer (g : ∀ i : S, L i.val) (hg : ∀ i, g i ∈ H i) :
    J g ∈ A := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  have he : Commute (I g) δ.val := by
    apply kpAdelicGL_ext
    intro v
    rw [map_mul, map_mul, kpOrbitInsert_eval]
    split
    · rename_i h
      have hm := hg ⟨v,h⟩
      change g ⟨v,h⟩ ∈ glCentralizer (P v δ) at hm
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hm
      exact hm
    · rw [one_mul, mul_one]
  exact Subtype.ext (((scalarSection_commute (determinantNorm K r (I g)) δ.val).inv_left.mul_left he).eq)

private theorem tail_commute (b : AdelicGL K r) (hb : ∀ v ∈ S, E v b = 1)
    (g : ∀ i : S, L i.val) : Commute (J g) (N b) := by
  have he : Commute (I g) b := by
    apply kpAdelicGL_ext
    intro v
    rw [map_mul, map_mul, kpOrbitInsert_eval]
    split
    · rename_i h
      rw [hb v h, mul_one, one_mul]
    · rw [one_mul, mul_one]
  exact he.map N

/-- The selected local conjugacy classes, with the quotient convention for
ordinary orbital integrals. -/
def kpAdelicOrbitCoordinates : LeftQuotient A → ∀ i : S, LeftQuotient (H i) :=
  kpOrbitCoordinates A H (fun i : S => P i.val) (fun a ha i => kpOrbitEval_centralizer δ a ha i.val)

/-- Representatives with arbitrary coordinates on `S` and a prescribed
set of tails, followed by determinant norm normalization. -/
def kpAdelicOrbitTail (B : Set (AdelicGL K r)) : Set (LeftQuotient A) :=
  kpOrbitTail A J (N '' B)

/-- The selected-place projection satisfies the quotient measure criterion
when the other coordinates have compact representatives. -/
theorem hasKPOrbitProjection_adelic
    [∀ i : S, T2Space (L i.val)] [∀ i : S, LocallyCompactSpace (L i.val)]
    [∀ i : S, SecondCountableTopology (L i.val)]
    (B : Set (AdelicGL K r)) (hB : IsCompact B) (hB₁ : ∀ b ∈ B, ∀ v ∈ S, E v b = 1)
    (μ : Measure (LeftQuotient A)) [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ g, MeasurePreserving (rightTranslate A g) μ μ) :
    HasKPOrbitProjection H (μ.restrict (kpAdelicOrbitTail S hr δ B))
      (kpAdelicOrbitCoordinates S δ) := by
  have hc (g : ∀ i : S, L i.val) (i : S) (y : L i.val) :
      Commute (P i.val (J g) * (g i)⁻¹) y := by
    have h := normalize_central hr (I g) i.val y
    rw [kpOrbitInsert_eval, dite_eq_left i.property] at h
    exact h
  apply hasKPOrbitProjection_tail A H (fun i : S => P i.val)
    (fun a ha i => kpOrbitEval_centralizer δ a ha i.val) J (N '' B) _
    (insert_centralizer S hr δ) _ hc (hB.image (N).continuous) _ _ μ hμ
  · intro i
    change IsClosed {g : L i.val | g⁻¹ * P i.val δ * g = P i.val δ}
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  · intro g i
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact hc g i _
  · rintro _ ⟨b, hb, rfl⟩ i
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    have h := normalize_central hr b i.val (P i.val δ)
    rwa [hB₁ b hb i.val i.property, inv_one, mul_one] at h
  · rintro _ ⟨b, hb, rfl⟩ g
    exact tail_commute S hr b (hB₁ b hb) g

end Langlands.KazhdanPatterson
