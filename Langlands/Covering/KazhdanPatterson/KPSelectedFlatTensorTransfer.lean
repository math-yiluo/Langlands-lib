import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization

/-! # Untwisting a selected tensor expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField
open Langlands.Covering.GenuineAutomorphic
open RestrictedProductCocycleData

attribute [local instance] trivialCoefficientAction

universe u v w

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => D.RestrictedLocalCovers
local notation "E" => D.cocycle.Extension
set_option quotPrecheck false in
local notation "E₀" q:arg => (D.localCocycle q).Extension
local notation "p" => kpNumberFieldAdelicProjection D

/-- A flat tensor expansion on families supported at the selected places determines the
selected factor of the untwisted section with the original normalized tails. -/
def KPSelectedFlatTensorTransferStatement : Prop :=
  ∀ (S : Finset V) (ν : Fin r → ℂ) (f : E → ℂ)
    (φ : (∀ q : S, E₀ q.val) → ℂ) (Φ : ∀ q : V, E₀ q → ℂ),
    (∀ q ∉ S, Φ q 1 = 1) →
    (∀ x : L, f (D.coverMap x) =
      φ (fun q => x q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (x q.val)) →
    ∀ {ι : Type w} (s : Finset ι) (c : ι → ℂ) (e : ι → ∀ q : S, E₀ q.val → ℂ) (b : ℂ),
      (∀ x : L, (∀ q ∉ S, x q = 1) →
        flatBorelFamily p f ν (D.coverMap x) = b * ∑ k ∈ s, c k * ∏ q : S, e k q (x q.val)) →
      ∀ x : L, f (D.coverMap x) =
        (∑ k ∈ s, (b * c k) * ∏ q : S,
          (kpLocalHeightCharacter D ν q.val (x q.val))⁻¹ * e k q (x q.val)) *
          ∏ᶠ q : {q // q ∉ S}, Φ q.val (x q.val)

theorem kpSelectedFlatTensorTransfer : KPSelectedFlatTensorTransferStatement.{u, v, w} D := by
  intro S ν f φ Φ hΦ hf ι s c e b hflat x
  let x₀ := D.restrictIn (S : Set V) x
  have h₀ (q : V) (hq : q ∉ S) : x₀ q = 1 := restrictIn_apply_of_notMem x hq
  have hx (q : S) : x₀ q.val = x q.val := restrictIn_apply_of_mem x q.property
  have htuple : (fun q : S => x₀ q.val) = (fun q : S => x q.val) := funext hx
  have hpad : f (D.coverMap x₀) = φ (fun q : S => x q.val) := by
    rw [hf, htuple]
    have htail (q : {q // q ∉ S}) : Φ q.val (x₀ q.val) = 1 :=
      (congrArg (Φ q.val) (h₀ q.val q.property)).trans (hΦ q.val q.property)
    simp_rw [htail, finprod_one, mul_one]
  have hsupp :
      Function.mulSupport (fun q => kpLocalEmbeddedIwasawaHeight D q ν (x₀ q)) ⊆ (S : Set V) := by
    intro q hq
    by_contra hn
    exact hq (kpLocalEmbeddedIwasawaHeight_eq_one_of_mem_liftedLevel D q ν (by
      rw [h₀ q hn]
      exact one_mem _))
  let H := ∏ q : S, kpLocalHeightCharacter D ν q.val (x q.val)
  have hheight : borelIwasawaHeightCharacter ν (p (D.coverMap x₀)) = H := by
    rw [borelIwasawaHeightCharacter_coverMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ hsupp]
    rw [← Finset.prod_attach]
    exact Finset.prod_congr rfl fun q _ => congrArg (kpLocalHeightCharacter D ν q.val) (hx q)
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => Complex.exp_ne_zero _
  have hv := hflat x₀ h₀
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, hheight, hpad] at hv
  simp_rw [hx] at hv
  rw [hf]
  congr 1
  calc
    φ (fun q : S => x q.val) = H⁻¹ * (H * φ (fun q : S => x q.val)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hH, one_mul]
    _ = H⁻¹ * (b * ∑ k ∈ s, c k * ∏ q : S, e k q (x q.val)) := by rw [hv]
    _ = _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [H, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      ac_rfl

end Langlands.KazhdanPatterson
