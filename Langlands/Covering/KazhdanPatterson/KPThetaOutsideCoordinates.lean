import Batteries.Tactic.OpenPrivate
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerInfiniteFactorStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws

/-! # The common factor of the star average outside a finite set -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open private complexUnit_exists_pow_eq from Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
open private infinite_coverMap_eq_one_iff from Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods

namespace TensorInterpolation

open Filter NumberField IsDedekindDomain KTheory Langlands.Global
open Langlands.Covering.GenuineAutomorphic RestrictedProductCocycleData
open _root_.MeasureTheory
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) (rootsOfUnity n K))

local notation "V" => KTheory.NumberFieldPlace K
local notation "Q" => HeightOneSpectrum (𝓞 K)
local notation "E" => D.cocycle.Extension
local notation "B" => D.RestrictedLocalCovers
local notation "F" => (Set.range (Sum.inl : Q → V))

private theorem fin_mem (x : B) : D.coverMap (D.restrictIn F x) ∈ kpFiniteAdelicCover D := by
  apply (infinite_coverMap_eq_one_iff D _).mpr
  intro w
  rw [restrictIn_apply_of_notMem x (by simp)]
  rfl

private theorem arch_mem [IsTotallyComplex K] (c : ℤ) (x : B)
    (hx : ∀ v, x v ∈ kpLocalTorusPreimage D v) :
    D.coverMap (D.restrictIn Fᶜ x) ∈ kpPowerCenterPreimage D c := by
  apply coverMap_mem_kpPowerCenterPreimage_of_finite_support D c
    (Finset.univ.image (Sum.inr : NumberField.InfinitePlace K → V))
  · rintro (v | v)
    · rw [restrictIn_apply_of_notMem x (by simp)]
      exact one_mem _
    rw [restrictIn_apply_of_mem x (by simp)]
    obtain ⟨t, ht⟩ := hx (.inr v)
    refine ⟨t, ⟨1, one_mem _, fun i => ?_⟩, ht⟩
    let e : (placeCompletion K (.inr v))ˣ ≃* ℂˣ := Units.mapEquiv
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex v)).toMulEquiv
    obtain ⟨a, ha⟩ := complexUnit_exists_pow_eq (n := n) (e (t i))
    refine ⟨e.symm a, ?_⟩
    change (e.symm a) ^ n = t i / 1
    rw [div_one, ← map_pow, ha, e.symm_apply_apply]
  · rintro (v | v) hv
    · exact restrictIn_apply_of_notMem x (by simp)
    · exact (hv (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)).elim

/-- The factor on the purely infinite family can be taken out of the
section average, because the infinite part of the averaging torus belongs
to the power center. -/
theorem average_factor [IsTotallyComplex K] (c : ℤ)
    {H : ∀ v, Subgroup (D.localCocycle v).Extension}
    (hH : IsKPLocalMaximalAbelianFamily D H)
    (S : Subgroup E) (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (χ : kpAdelicLocalProduct D H →* ℂˣ)
    [MeasurableSpace (kpAdelicLocalProduct D H ⧸ S.subgroupOf (kpAdelicLocalProduct D H))]
    (μ : Measure (kpAdelicLocalProduct D H ⧸ S.subgroupOf (kpAdelicLocalProduct D H)))
    {a f : E → ℂ} (ha : HasKPInfiniteFactor D a f)
    (hl : ∀ h ∈ kpPowerCenterPreimage D c, ∃ d : ℂ, ∀ g, f (h * g) = d * f g) :
    ∃ b : B → ℂ, ∀ x : B,
      kpSectionAverage (kpNumberFieldAdelicProjection D) _ S hB χ μ f (D.coverMap x) =
        b (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)) := by
  obtain ⟨b, hb⟩ := ha
  let L := kpAdelicLocalProduct D H
  have aux (q : L ⧸ S.subgroupOf L) (y : B) : ∃ t : ℂ, ∀ x : B, D.restrictIn F x = y →
      kpSectionAverageIntegrand (kpNumberFieldAdelicProjection D) L S hB χ f (D.coverMap x) q =
        t * a (D.coverMap (D.restrictIn Fᶜ x)) := by
    obtain ⟨z, hz, he⟩ := (kpCosetRepresentative L S q).property
    obtain ⟨d, hd⟩ := hl _ (arch_mem D c z (fun v => hH.1 v (hz v)))
    let m : kpFiniteAdelicCover D := ⟨_, fin_mem D z⟩
    let k : kpFiniteAdelicCover D := ⟨_, fin_mem D y⟩
    let u := kpCosetRepresentative L S q
    let w := ((χ u : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨u, hB u.2⟩ : ℂ))⁻¹
    refine ⟨w * (d * b (m * k)), fun x hx => ?_⟩
    have he' : (u : E) * D.coverMap x = D.coverMap (D.restrictIn Fᶜ z) *
        ((m * k : kpFiniteAdelicCover D).val * D.coverMap (D.restrictIn Fᶜ x)) := by
      change _ = _ * (D.coverMap (D.restrictIn F z) * D.coverMap (D.restrictIn F y) * _)
      rw [← show D.coverMap z = (u : E) from he, ← hx, D.restrictIn_restrictIn,
        mul_assoc (D.coverMap (D.restrictIn F z)), D.coverMap_restrictIn_mul_restrictIn_compl,
        ← mul_assoc, ← (D.commute_coverMap_restrictIn_restrictIn_compl F z z).eq,
        D.coverMap_restrictIn_mul_restrictIn_compl]
    change w * f ((u : E) * D.coverMap x) = _
    rw [he', hd, hb (m * k) _ (by
      intro v
      change (D.restrictIn Fᶜ x (.inl v)).right = 1
      rw [restrictIn_apply_of_notMem x (by simp)]
      rfl), mul_assoc, mul_assoc]
  choose t ht using aux
  refine ⟨fun y => ∫ q, t q y ∂μ, fun x => ?_⟩
  unfold kpSectionAverage
  rw [← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => ht q _ x rfl)

set_option maxHeartbeats 1600000
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
local notation "L" => D.liftedLevelAway (Sum.inl '' (S : Set Q))

omit [NeZero n] in
private theorem factor_of_level {f a : E → ℂ} {b : B → ℂ}
    (hf : ∀ x : B, f (D.coverMap x) = b (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (hl : ∀ k ∈ L, ∀ x, f (x * k) = f x) (x z : B)
    (he : ∀ v ∈ S, x (.inl v) = z (.inl v))
    (hm : ∀ v : Q, (x (.inl v))⁻¹ * z (.inl v) ∈ D.liftedLevel (.inl v)) :
    f (D.coverMap x) = b (D.restrictIn F z) * a (D.coverMap (D.restrictIn Fᶜ x)) := by
  let w := D.restrictIn F z * D.restrictIn Fᶜ x
  have hw (v : Q) : w (.inl v) = z (.inl v) := by
    change D.restrictIn F z (.inl v) * D.restrictIn Fᶜ x (.inl v) = _
    rw [restrictIn_apply_of_mem z (by simp), restrictIn_apply_of_notMem x (by simp), mul_one]
  have hw' (v : NumberField.InfinitePlace K) : w (.inr v) = x (.inr v) := by
    change D.restrictIn F z (.inr v) * D.restrictIn Fᶜ x (.inr v) = _
    rw [restrictIn_apply_of_notMem z (by simp), restrictIn_apply_of_mem x (by simp), one_mul]
  have hk : D.coverMap (x⁻¹ * w) ∈ L := by
    refine D.mem_liftedLevelAway_iff.mpr ⟨x⁻¹ * w, ?_, ?_, rfl⟩
    · intro i
      change (x i)⁻¹ * w i ∈ _
      cases i with
      | inl v => rw [hw]; exact hm v
      | inr v => rw [hw', inv_mul_cancel]; exact one_mem _
    · rintro j ⟨v, hv, rfl⟩
      change (x (.inl v))⁻¹ * w (.inl v) = 1
      rw [hw, he v hv, inv_mul_cancel]
  have h₁ : D.restrictIn F w = D.restrictIn F z := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · rw [restrictIn_apply_of_mem w (by simp), restrictIn_apply_of_mem z (by simp), hw]
    · rw [restrictIn_apply_of_notMem w (by simp), restrictIn_apply_of_notMem z (by simp)]
  have h₂ : D.restrictIn Fᶜ w = D.restrictIn Fᶜ x := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · rw [restrictIn_apply_of_notMem w (by simp), restrictIn_apply_of_notMem x (by simp)]
    · rw [restrictIn_apply_of_mem w (by simp), restrictIn_apply_of_mem x (by simp), hw']
  rw [← hl _ hk, ← map_mul, mul_inv_cancel_left, hf, h₁, h₂]

omit [NeZero n] in
private theorem arch_eq {x y : B} (h : ∀ v, x (.inr v) = y (.inr v)) :
    D.restrictIn Fᶜ x = D.restrictIn Fᶜ y := by
  apply RestrictedProduct.ext
  rintro (v | v)
  · rw [restrictIn_apply_of_notMem x (by simp), restrictIn_apply_of_notMem y (by simp)]
  · rw [restrictIn_apply_of_mem x (by simp), restrictIn_apply_of_mem y (by simp), h]

omit [NeZero n] in
private theorem swap_aux {f g a : E → ℂ} {b d : B → ℂ}
    (hf : ∀ x : B, f (D.coverMap x) = b (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (hg : ∀ x : B, g (D.coverMap x) = d (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (hl : ∀ k ∈ L, ∀ x, f (x * k) = f x) (hl' : ∀ k ∈ L, ∀ x, g (x * k) = g x)
    (hs : ∀ v ∉ S, ∀ x y : B, f (D.coverMap x) * g (D.coverMap y) =
      f (D.coverMap (D.replaceAt x (.inl v) (y (.inl v)))) *
      g (D.coverMap (D.replaceAt y (.inl v) (x (.inl v)))))
    (t : Finset Q) (ht : ∀ v ∈ t, v ∉ S) (x y z w : B)
    (he : ∀ v ∈ S, x (.inl v) = z (.inl v) ∧ y (.inl v) = w (.inl v))
    (ha : ∀ v, x (.inr v) = w (.inr v) ∧ y (.inr v) = z (.inr v))
    (hsw : ∀ v ∈ t, x (.inl v) = w (.inl v) ∧ y (.inl v) = z (.inl v))
    (hm : ∀ v ∉ t, (x (.inl v))⁻¹ * z (.inl v) ∈ D.liftedLevel (.inl v) ∧
      (y (.inl v))⁻¹ * w (.inl v) ∈ D.liftedLevel (.inl v)) :
    f (D.coverMap x) * g (D.coverMap y) = f (D.coverMap z) * g (D.coverMap w) := by
  induction t using Finset.induction_on generalizing x y with
  | empty =>
    rw [factor_of_level D S hf hl x z (fun i hi => (he i hi).1) (fun i => (hm i (by simp)).1),
      factor_of_level D S hg hl' y w (fun i hi => (he i hi).2) (fun i => (hm i (by simp)).2),
      hf z, hg w, arch_eq D (x := x) (y := w) (fun v => (ha v).1),
      arch_eq D (x := y) (y := z) (fun v => (ha v).2)]
    ring
  | @insert i t hi ih =>
    have hn := ht i (Finset.mem_insert_self _ _)
    rw [hs i hn]
    apply ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    · intro j hj
      have h : (Sum.inl j : V) ≠ .inl i := by simpa using ne_of_mem_of_not_mem hj hn
      rw [replaceAt_apply_of_ne x h, replaceAt_apply_of_ne y h]
      exact he j hj
    · intro v
      rw [replaceAt_apply_of_ne x (by simp), replaceAt_apply_of_ne y (by simp)]
      exact ha v
    · intro j hj
      have h : (Sum.inl j : V) ≠ .inl i := by simpa using ne_of_mem_of_not_mem hj hi
      rw [replaceAt_apply_of_ne x h, replaceAt_apply_of_ne y h]
      exact hsw j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases h : j = i
      · subst j
        obtain ⟨h₁, h₂⟩ := hsw i (Finset.mem_insert_self _ _)
        rw [replaceAt_apply_self, replaceAt_apply_self, h₁, h₂, inv_mul_cancel, inv_mul_cancel]
        exact ⟨one_mem _, one_mem _⟩
      have hn' : (Sum.inl j : V) ≠ .inl i := by simpa using h
      rw [replaceAt_apply_of_ne x hn', replaceAt_apply_of_ne y hn']
      exact hm j (by simp [h, hj])

variable {G : S → Type*} [∀ i, Group (G i)]
  (e : ∀ i : S, G i ≃* (D.localCocycle (.inl i.val)).Extension)

omit [NeZero n] in
/-- Insert the selected local variables in a restricted family. -/
def slots (x : ∀ i, G i) (b : B) : B := by
  let g : ∀ j : V, (D.localCocycle j).Extension := fun j => match j with
    | .inl v => if h : v ∈ S then e ⟨v,h⟩ (x ⟨v,h⟩) else b (.inl v)
    | .inr v => b (.inr v)
  have hS := (S.map (Function.Embedding.inl : Q ↪ V)).finite_toSet
  refine ⟨g, (hS.eventually_cofinite_notMem.and b.2).mono ?_⟩
  rintro (v | v) ⟨hv, hb⟩
  · have hn : v ∉ S := fun h => hv (Finset.mem_map.mpr ⟨v, h, rfl⟩)
    simp only [g, dite_eq_right hn]
    exact hb
  · exact hb

omit [NeZero n]

theorem slots_at (x : ∀ i, G i) (b : B) (i : S) :
    slots D S e x b (.inl i.val) = e i (x i) := by
  change (if h : i.val ∈ S then e ⟨_,h⟩ (x ⟨_,h⟩) else b (.inl i.val)) = _
  rw [dite_eq_left i.property]

private theorem slots_off (x : ∀ i, G i) (b : B) {v : Q} (h : v ∉ S) :
    slots D S e x b (.inl v) = b (.inl v) := by
  change (if hv : v ∈ S then e ⟨_,hv⟩ (x ⟨_,hv⟩) else b (.inl v)) = _
  rw [dite_eq_right h]

theorem slots_surj (y : E) : ∃ x b, D.coverMap (slots D S e x b) = y := by
  obtain ⟨b, rfl⟩ := D.coverMap_surjective y
  let x := fun i : S => (e i).symm (b (.inl i.val))
  refine ⟨x, b, congrArg D.coverMap ?_⟩
  apply RestrictedProduct.ext
  rintro (v | v)
  · by_cases hv : v ∈ S
    · rw [slots_at D S e x b ⟨v,hv⟩]
      exact (e ⟨v,hv⟩).apply_symm_apply _
    · exact slots_off D S e x b hv
  · rfl


theorem slots_update [DecidableEq (↥S)] (x : ∀ i, G i) (b : B) (i : S) (t : G i) :
    slots D S e (Function.update x i t) b = D.replaceAt (slots D S e x b) (.inl i.val) (e i t) := by
  apply RestrictedProduct.ext
  rintro (v | v)
  · by_cases h : v = i.val
    · subst v
      rw [replaceAt_apply_self, slots_at, Function.update_self]
    rw [replaceAt_apply_of_ne _ (show (Sum.inl v : V) ≠ .inl i.val by simpa using h)]
    by_cases hv : v ∈ S
    · have h' : (⟨v,hv⟩ : S) ≠ i := fun he => h (congrArg Subtype.val he)
      rw [slots_at D S e _ _ ⟨v,hv⟩, slots_at D S e x b ⟨v,hv⟩, Function.update_of_ne h']
    · rw [slots_off D S e _ _ hv, slots_off D S e x b hv]
  · rw [replaceAt_apply_of_ne _ (by simp)]
    rfl

theorem slots_mul [DecidableEq (↥S)] (x : ∀ i, G i) (b : B) (i : S) (t : G i) :
    D.coverMap (slots D S e (Function.update x i (x i * t)) b) =
      D.coverMap (slots D S e x b) * D.localEmbedding (.inl i.val) (e i t) := by
  have h := slots_update D S e x b i (x i)
  rw [Function.update_eq_self] at h
  rw [slots_update, map_mul, ← D.coverMap_replaceAt_mul_localEmbedding, ← h]

/-- Local swaps off the selected set imply proportionality in all remaining variables. -/
theorem slots_line {f g a : E → ℂ} {b d : B → ℂ}
    (hf : ∀ x : B, f (D.coverMap x) = b (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (hg : ∀ x : B, g (D.coverMap x) = d (D.restrictIn F x) * a (D.coverMap (D.restrictIn Fᶜ x)))
    (hl : ∀ k ∈ L, ∀ x, f (x * k) = f x) (hl' : ∀ k ∈ L, ∀ x, g (x * k) = g x)
    (hs : ∀ v ∉ S, ∀ x y : B, f (D.coverMap x) * g (D.coverMap y) =
      f (D.coverMap (D.replaceAt x (.inl v) (y (.inl v)))) *
      g (D.coverMap (D.replaceAt y (.inl v) (x (.inl v)))))
    (x z : ∀ i, G i) (p q : B) :
    f (D.coverMap (slots D S e x p)) * g (D.coverMap (slots D S e z q)) =
      f (D.coverMap (slots D S e x q)) * g (D.coverMap (slots D S e z p)) := by
  have h : {i : V | ¬ (p i ∈ D.liftedLevel i ∧ q i ∈ D.liftedLevel i)}.Finite :=
    eventually_cofinite.mp (p.2.and q.2)
  have h' := h.preimage (f := Sum.inl) Sum.inl_injective.injOn
  apply swap_aux D S hf hg hl hl' hs (h'.toFinset \ S) (fun _ hv => (Finset.mem_sdiff.mp hv).2)
  · intro v hv
    rw [slots_at D S e x p ⟨v,hv⟩, slots_at D S e x q ⟨v,hv⟩,
        slots_at D S e z p ⟨v,hv⟩, slots_at D S e z q ⟨v,hv⟩]
    exact ⟨rfl,rfl⟩
  · exact fun _ => ⟨rfl,rfl⟩
  · intro v hv
    have hn := (Finset.mem_sdiff.mp hv).2
    simp only [slots_off D S e _ _ hn, and_self]
  · intro v hv
    by_cases hn : v ∈ S
    · rw [slots_at D S e x p ⟨v,hn⟩, slots_at D S e x q ⟨v,hn⟩,
        slots_at D S e z p ⟨v,hn⟩, slots_at D S e z q ⟨v,hn⟩, inv_mul_cancel, inv_mul_cancel]
      exact ⟨one_mem _, one_mem _⟩
    have hpq : p (.inl v) ∈ D.liftedLevel (.inl v) ∧ q (.inl v) ∈ D.liftedLevel (.inl v) := by
      by_contra hb
      exact hv (Finset.mem_sdiff.mpr ⟨h'.mem_toFinset.mpr hb, hn⟩)
    rw [slots_off D S e x p hn, slots_off D S e x q hn, slots_off D S e z p hn,
        slots_off D S e z q hn]
    exact ⟨mul_mem (inv_mem hpq.1) hpq.2, mul_mem (inv_mem hpq.2) hpq.1⟩

end TensorInterpolation
end Langlands.KazhdanPatterson
