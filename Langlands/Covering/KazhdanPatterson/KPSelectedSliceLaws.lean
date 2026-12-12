import Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor
import Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement

/-! # Local laws of the selected slices -/

noncomputable section

open Filter Function MeasureTheory Langlands.KTheory Langlands.Global
open NumberField hiding FinitePlace
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

open private padPlaces padPlaces_apply_mem padPlaces_apply_notMem padPlaces_update from
  Langlands.Covering.KazhdanPatterson.KPSectionAverageSelectedTensor
open private borelIwasawaHeightCharacter_coverMap_restrictIn from
  Langlands.Covering.KazhdanPatterson.KPPlaceHeightFactorization

universe u v

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K
set_option hygiene false in
local notation "G" => D.cocycle.Extension
set_option hygiene false in
local notation "E" q:max => (D.localCocycle q).Extension
set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D
set_option hygiene false in
local notation "Par" => (Fin r → ℂ)

variable {S : Finset V} (φ : (∀ q : S, E q.val) → ℂ)
  (q : S) (y : ∀ t : S, E t.val)

/-- The point with the prescribed other coordinates and identity at the slicing place. -/
def kpSelectedSliceBase : G :=
  D.coverMap (padPlaces D S (update y q 1))

variable {ψ : G → ℂ} {Φ : ∀ q : V, E q → ℂ}
  (hΦ : ∀ q ∉ S, Φ q 1 = 1)
  (hψ : ∀ z : D.RestrictedLocalCovers, ψ (D.coverMap z) =
    φ (fun t => z t.val) * ∏ᶠ t : {t // t ∉ S}, Φ t.val (z t.val))

include hΦ hψ in
omit [NeZero n] in
/-- A selected slice is obtained by evaluating the adelic function on the local
embedding times the slice base. -/
theorem kpSelectedSlice_eq (g : E q.val) :
    φ (update y q g) = ψ (D.localEmbedding q.val g * kpSelectedSliceBase D q y) := by
  rw [kpSelectedSliceBase, padPlaces_update, D.localEmbedding_mul_coverMap_replaceAt, mul_one,
    ← padPlaces_update, hψ]
  simp_rw [padPlaces_apply_mem D (update y q g)]
  rw [finprod_congr (fun t => by rw [padPlaces_apply_notMem D _ t.property, hΦ _ t.property]),
    finprod_one, mul_one]

/-- The height of an identity-padded tuple is the product of its selected heights. -/
theorem kpSelectedPaddedHeight (ν : Par) (z : ∀ t : S, E t.val) :
    borelIwasawaHeightCharacter ν (p (D.coverMap (padPlaces D S z))) =
      ∏ t : S, kpLocalHeightCharacter D ν t.val (z t) := by
  have h : D.restrictIn (S : Set V) (padPlaces D S z) = padPlaces D S z := by
    apply RestrictedProduct.ext
    intro t
    by_cases ht : t ∈ S
    · exact RestrictedProductCocycleData.restrictIn_apply_of_mem _ ht
    · rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _ ht,
        padPlaces_apply_notMem D z ht]
  rw [← h, borelIwasawaHeightCharacter_coverMap_restrictIn, ← Finset.prod_attach]
  exact Finset.prod_congr rfl fun t _ => by
    rw [padPlaces_apply_mem D z t, kpLocalEmbeddedIwasawaHeight]

/-- The height of a fixed point at the negative parameter is the entire
reciprocal of its height. -/
theorem kpSelectedHeight_neg (g : AdelicGL K r) (ν : Par) :
    borelIwasawaHeightCharacter (-ν) g * borelIwasawaHeightCharacter ν g = 1 := by
  simp only [borelIwasawaHeightCharacter, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem differentiable_kpSelectedHeight_neg (g : AdelicGL K r) :
    Differentiable ℂ (fun ν : Par => borelIwasawaHeightCharacter (-ν) g) := by
  unfold borelIwasawaHeightCharacter
  refine Complex.differentiable_exp.comp (Differentiable.fun_sum fun i _ => ?_)
  exact (differentiable_apply i).neg.const_mul _

include hΦ hψ in
/-- The flat local slice differs from the original flat family at the corresponding
adelic point by the reciprocal of the height of the other coordinates. -/
theorem kpSelectedSlice_flat (ν : Par) (g : E q.val) :
    kpLocalHeightCharacter D ν q.val g * φ (update y q g) =
      borelIwasawaHeightCharacter (-ν) (p (kpSelectedSliceBase D q y)) *
        flatBorelFamily p ψ ν (D.localEmbedding q.val g * kpSelectedSliceBase D q y) := by
  have harg : D.localEmbedding q.val g * kpSelectedSliceBase D q y =
      D.coverMap (padPlaces D S (update y q g)) := by
    rw [kpSelectedSliceBase, padPlaces_update, D.localEmbedding_mul_coverMap_replaceAt,
      mul_one, ← padPlaces_update]
  have hone : kpLocalHeightCharacter D ν q.val 1 = 1 := by
    rw [kpLocalHeightCharacter, map_one, map_one]
    exact borelIwasawaHeightCharacter_eq_one_of_mem_standardCompact ν (one_mem _)
  have hheight : borelIwasawaHeightCharacter ν (p (D.localEmbedding q.val g *
      kpSelectedSliceBase D q y)) =
      kpLocalHeightCharacter D ν q.val g *
        borelIwasawaHeightCharacter ν (p (kpSelectedSliceBase D q y)) := by
    rw [harg, kpSelectedSliceBase, kpSelectedPaddedHeight, kpSelectedPaddedHeight]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun t => kpLocalHeightCharacter D ν t.val (update y q g t)) (Finset.mem_univ q),
      ← Finset.mul_prod_erase Finset.univ
        (fun t => kpLocalHeightCharacter D ν t.val (update y q 1 t)) (Finset.mem_univ q)]
    simp only [update_self, hone, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro t ht
    simp only [update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, hheight, kpSelectedSlice_eq D φ q y hΦ hψ,
    ← mul_assoc, mul_left_comm (borelIwasawaHeightCharacter (-ν) _),
    kpSelectedHeight_neg, mul_one]

variable [∀ v, TopologicalSpace (E v)] [∀ v, IsTopologicalGroup (E v)]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (E v)))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* G)
  (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ)
  (H : ∀ v, Subgroup (E v)) (hB : kpAdelicLocalProduct D H ≤ borelPreimage p)
  (χ : kpAdelicLocalProduct D H →* ℂˣ)

private local instance : TopologicalSpace G := D.adelicTopology

include hΦ hψ in
/-- A finite-place slice obeys the local inducing law and has an open right
stabilizer, obtained by pulling the finite level back through the slice evaluation. -/
theorem kpSelectedFiniteSlice_mem_induced
    (hlevel : HasFiniteLevel p ψ)
    (hlaw : IsBorelInducedLaw p (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) _ hB χ ψ)
    (v : FinitePlace K) (hv : (Sum.inl v : V) ∈ S)
    (y : ∀ t : S, E t.val) :
    (fun g => φ (update y ⟨Sum.inl v, hv⟩ g)) ∈
      kpLocalInducedFunctions D hA (Sum.inl v) (H (Sum.inl v))
        (kpLocalSphericalCharacter D H hB χ (Sum.inl v)) := by
  let := D.adelic_isTopologicalGroup hOpen
  let q : S := ⟨.inl v, hv⟩
  let j := D.localEmbedding q.val
  let b := kpSelectedSliceBase D q y
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let f : E q.val → ℂ := fun g => φ (update y q g)
  have hf (g : E q.val) : f g = ψ (j g * b) := kpSelectedSlice_eq D φ q y hΦ hψ g
  change (∀ (m : H q.val) (u g : E q.val), u ∈ kpLocalLiftedUnipotent D hA q.val →
      f (m.val * u * g) = (kpLocalSphericalCharacter D H hB χ q.val m : ℂ) * f g) ∧ _
  constructor
  · intro m u g hu
    rw [hf, hf]
    calc
      ψ (j (m.val * u * g) * b) = ψ (j m.val * (j u * (j g * b))) := by
        simp only [map_mul, mul_assoc]
      _ = _ := by
        rw [coe_kpLocalSphericalCharacter]
        have h := hlaw.1 (kpLocalSubgroupEmbedding D H q.val m) (j u * (j g * b))
        have hU : ψ (j u * (j g * b)) = ψ (j g * b) :=
          apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift U.isUnipotentLift
            hlaw.2 q.val hu _
        rw [hU] at h
        exact h
  · let τ := Whittaker.rightTranslation ℂ (E q.val)
    let : MulAction (E q.val) (E q.val → ℂ) := Langlands.Compact.CharZero.representationAction τ
    let W := MulAction.stabilizer (E q.val) f
    refine ⟨W, W.isOpen_of_mem_nhds (g := 1) ?_, ?_⟩
    · have hcont : Continuous fun k : E q.val => b⁻¹ * j k * b :=
        (continuous_const.mul (D.continuous_localEmbedding hOpen q.val)).mul continuous_const
      have h := hcont.continuousAt (x := 1)
      change Tendsto _ (𝓝 1) (𝓝 (b⁻¹ * j 1 * b)) at h
      rw [show b⁻¹ * j 1 * b = 1 by rw [map_one, mul_one, inv_mul_cancel]] at h
      filter_upwards [h.eventually hlevel] with k hk
      have hinf : AdelicGL.infinite K r (p (b⁻¹ * j k * b)) = 1 := by
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
          infinite_kpNumberFieldAdelicProjection_localEmbedding D v k, mul_one, inv_mul_cancel]
      change (fun g => f (g * k)) = f
      funext g
      rw [hf, hf, map_mul, show j g * j k * b = (j g * b) * (b⁻¹ * j k * b) by group]
      exact hk hinf _
    · intro g k hk
      exact congrFun (show (fun g => f (g * k)) = f from hk) g

end Langlands.KazhdanPatterson
