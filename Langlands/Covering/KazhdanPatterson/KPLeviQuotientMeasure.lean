import Langlands.Covering.KazhdanPatterson.KPLeviCentralAverage

/-! # Right invariance of a product measure on a central cover -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson.PowerAdaptedSection
open Global Global.LeftCosetSpace _root_.MeasureTheory

variable {I M : Type} [Fintype I] [Group M] {G : I → Type} [∀ i, Group (G i)]
  {Γ N : ∀ i, Subgroup (G i)} [∀ i, MeasurableSpace (G i)]
  [∀ i, MeasurableSpace (LeftCosetSpace (Γ i))]
  (s : ∀ i, PowerAdaptedSection (Γ i) (N i)) (j : ∀ i, G i →* M) (Λ : Subgroup M)
  [MeasurableSpace (LeftCosetSpace Λ)] (D : ∀ i, BlockQuotientMeasure (Γ i))

/-- Push the product of the block measures forward by multiplication of representatives. -/
def quotientMeasure : Measure (LeftCosetSpace Λ) :=
  (Measure.pi fun i => (D i).ν).map (quotientProduct s j Λ)

theorem quotientMeasure_finite : IsFiniteMeasure (quotientMeasure s j Λ D) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  unfold quotientMeasure
  infer_instance

theorem quotientMeasure_ne_zero (hf : Measurable (quotientProduct s j Λ)) :
    quotientMeasure s j Λ D ≠ 0 := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  apply (Measure.map_ne_zero_iff hf.aemeasurable).mpr
  rw [← Measure.measure_univ_ne_zero, Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Measure.measure_univ_ne_zero.mpr (D i).hne)

/-- Exact equivariance under a tuple suffices for invariance under its image. -/
theorem quotientMeasure_translate (hf : Measurable (quotientProduct s j Λ))
    (m : M) (hm : Measurable (rightTranslate Λ m)) (u : ∀ i, G i)
    (h : ∀ x, quotientProduct s j Λ (fun i => rightTranslate (Γ i) (u i) (x i)) =
      rightTranslate Λ m (quotientProduct s j Λ x)) :
    MeasurePreserving (rightTranslate Λ m) (quotientMeasure s j Λ D) (quotientMeasure s j Λ D) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  have hu := measurePreserving_pi _ _ (fun i => (D i).hν (u i))
  refine ⟨hm,?_⟩
  unfold quotientMeasure
  rw [Measure.map_map hm hf, show rightTranslate Λ m ∘ quotientProduct s j Λ =
    quotientProduct s j Λ ∘ (fun x i => rightTranslate (Γ i) (u i) (x i)) from (funext h).symm,
    ← Measure.map_map hf hu.measurable, hu.map_eq]

variable [DecidableEq I] {H : I → Type} [∀ i, Group (H i)]
  (φ : M →* ∀ i, H i) (π : ∀ i, G i →* H i)
  (hj : ∀ i x, φ (j i x) = Pi.mulSingle i (π i x))
  {A : Type} [Group A] (ι : A →* M) (hker : ∀ z, φ z = 1 → ∃ a, ι a = z)
  (hΓ : ∀ i, ∀ a ∈ Γ i, j i a ∈ Λ)

omit [∀ i, MeasurableSpace (G i)] in
include hj in
theorem projected_blockOrderedProduct (u : ∀ i, G i) :
    φ (blockOrderedProduct fun i => j i (u i)) = fun i => π i (u i) := by
  simp only [map_blockOrderedProduct, hj, blockOrderedProduct_single]

omit [MeasurableSpace (LeftCosetSpace Λ)] in
include hj hker hΓ in
/-- The discrepancy in a translation projects to a product of left subgroup elements.
Removing this product leaves only an element of the kernel. -/
theorem quotientProduct_translate_mod_center (m : M) (u : ∀ i, G i) (hu : ∀ i, π i (u i) = φ m i)
    (x : ∀ i, LeftCosetSpace (Γ i)) :
    ∃ a, quotientProduct s j Λ (fun i => rightTranslate (Γ i) (u i) (x i)) =
      rightTranslate Λ (ι a) (rightTranslate Λ m (quotientProduct s j Λ x)) := by
  let v := fun i => (s i).rep (x i)
  let w := fun i => (s i).rep (rightTranslate (Γ i) (u i) (x i))
  let δ := fun i => w i * (v i * u i)⁻¹
  have hd (i) : δ i ∈ Γ i := by
    apply (mk_eq_mk_iff (Γ i) (v i * u i) (w i)).mp
    rw [← rightTranslate_mk]
    simp only [v,w,mk_rep]
  let b := fun y : ∀ i, G i => blockOrderedProduct (fun i => j i (y i))
  have hb (y) : φ (b y) = fun i => π i (y i) := projected_blockOrderedProduct j φ π hj y
  have he : φ (b δ * (b v * m)) = φ (b w) := by
    rw [map_mul, map_mul, hb, hb, hb]
    funext i
    simp only [Pi.mul_apply, δ, map_mul, map_inv, hu, inv_mul_cancel_right]
  obtain ⟨a,ha⟩ := hker ((b δ * (b v * m))⁻¹ * b w) (by rw [map_mul, map_inv, he, inv_mul_cancel])
  have hw : b w = b δ * (b v * m * ι a) := by rw [ha, ← mul_assoc, mul_inv_cancel_left]
  refine ⟨a,?_⟩
  change LeftCosetSpace.mk Λ (b w) = LeftCosetSpace.mk Λ (b v * m * ι a)
  rw [hw]
  exact mk_subgroup_mul Λ ⟨_,blockOrderedProduct_mem (fun i => hΓ i _ (hd i))⟩ _

include hj hker hΓ in
/-- Invariance under the finite centre implies full right invariance of the pushforward. -/
theorem quotientMeasure_invariant [Fintype A] (hπ : ∀ i, Function.Surjective (π i))
    (hc : ∀ a m, Commute (ι a) m) (hf : Measurable (quotientProduct s j Λ))
    (hT : ∀ a, MeasurePreserving (rightTranslate Λ (ι a)) (quotientMeasure s j Λ D)
      (quotientMeasure s j Λ D)) (m : M) (hm : Measurable (rightTranslate Λ m)) :
    MeasurePreserving (rightTranslate Λ m) (quotientMeasure s j Λ D) (quotientMeasure s j Λ D) := by
  let : ∀ i, IsFiniteMeasure (D i).ν := fun i => (D i).hfin
  choose u hu using fun i => hπ i (φ m i)
  refine measurePreserving_of_central_orbit (fun a => rightTranslate Λ (ι a)) ?_ hf hT
    (measurePreserving_pi _ _ (fun i => (D i).hν (u i))) hm ?_
    (quotientProduct_translate_mod_center s j Λ φ π hj ι hker hΓ m u hu)
  · intro a b y
    rw [map_mul, rightTranslate_mul]
  · intro a y
    rw [rightTranslate_mul, rightTranslate_mul, (hc a m).eq]

end Langlands.KazhdanPatterson.PowerAdaptedSection
