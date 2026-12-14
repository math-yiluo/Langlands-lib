import Langlands.Covering.KazhdanPatterson.AdelicTopology

/-! # Central coordinates on restricted product quotients -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Function
open scoped RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H]

/-- A quotient injective on each local factor detects centrality coordinate by coordinate. -/
theorem kpTrace_mem_center_iff (q : (Πʳ i, [G i, K i]) →* H) (hq : Surjective q)
    (hi : ∀ i, Injective (fun y : G i => q (RestrictedProduct.mulSingle K i y)))
    (x : Πʳ i, [G i, K i]) : q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i) := by
  constructor
  · intro hx i
    apply Subgroup.mem_center_iff.mpr
    intro y
    have he : RestrictedProduct.mulSingle K i (x i * y * (x i)⁻¹) =
        x * RestrictedProduct.mulSingle K i y * x⁻¹ := by
      apply RestrictedProduct.ext
      intro j
      simp only [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
      by_cases hj : j = i
      · subst j
        simp only [RestrictedProduct.mulSingle_eq_same]
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj, RestrictedProduct.mulSingle_eq_of_ne _ _ hj,
          mul_one, mul_inv_cancel]
    have he' : x i * y * (x i)⁻¹ = y := by
      apply hi i
      dsimp only
      rw [he, map_mul, map_mul, map_inv, ← Subgroup.mem_center_iff.mp hx,
        mul_assoc, mul_inv_cancel, mul_one]
    exact (mul_inv_eq_iff_eq_mul.mp he').symm
  · intro hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z,rfl⟩ := hq y
    rw [← map_mul, ← map_mul]
    apply congrArg q
    apply RestrictedProduct.ext
    exact fun i => Subgroup.mem_center_iff.mp (hx i) (z i)

attribute [local instance] trivialCoefficientAction

theorem RestrictedProductCocycleData.coverMap_mem_center_iff [Nonempty ι]
    {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData K A) (x : D.RestrictedLocalCovers) :
    D.coverMap x ∈ Subgroup.center D.cocycle.Extension ↔
      ∀ i, x i ∈ Subgroup.center (D.localCocycle i).Extension :=
  kpTrace_mem_center_iff D.coverMap D.coverMap_surjective D.localEmbedding_injective x

namespace kpTraceCentreCoordinates

local notation "Z" => fun i => Subgroup.center (G i)

/-- Insert a finite tuple of central elements with identity elsewhere. -/
def insert (K : ∀ i, Subgroup (G i)) (S : Finset ι) (t : ∀ i : S, Z i) : Πʳ i, [G i, K i] :=
  ⟨fun i => if hi : i ∈ S then (t ⟨i,hi⟩).val else 1, by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
    rw [dite_eq_right (show i ∉ S from hi)]
    exact (K i).one_mem⟩

theorem continuous_insert [∀ i, TopologicalSpace (G i)] (K : ∀ i, Subgroup (G i)) (S : Finset ι) :
    Continuous (insert K S) := by
  let T := (S : Set ι)ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  let f (t : ∀ i : S, Z i) : Πʳ i, [G i, K i]_[𝓟 T] :=
    ⟨(insert K S t).1, eventually_principal.mpr fun i hi => by
      change (if h : i ∈ S then (t ⟨i,h⟩).val else 1) ∈ K i
      rw [dite_eq_right (show i ∉ S from hi)]
      exact (K i).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <|
    continuous_pi fun i => by
      change Continuous (fun t : ∀ i : S, Z i => if h : i ∈ S then (t ⟨i,h⟩).val else (1 : G i))
      by_cases hi : i ∈ S
      · simp only [dite_eq_left hi]
        exact continuous_subtype_val.comp (continuous_apply _)
      · simp only [dite_eq_right hi]
        exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hT).comp hf

variable (q : (Πʳ i, [G i, K i]) →* H)
  (hc : ∀ x, q x ∈ Subgroup.center H ↔ ∀ i, x i ∈ Subgroup.center (G i))

/-- Apply the quotient to a restricted family of local central elements. -/
def lift (y : ∀ i, Z i) (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i) : Subgroup.center H :=
  ⟨q ⟨fun i => (y i).val, hy⟩, (hc _).mpr fun i => (y i).property⟩

include hc in
theorem exists_lift (hq : Surjective q) (z : Subgroup.center H) :
    ∃ (y : ∀ i, Z i) (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i), lift q hc y hy = z := by
  obtain ⟨x,hx⟩ := hq z.val
  have h := (hc x).mp (hx.symm ▸ z.property)
  exact ⟨fun i => ⟨x i, h i⟩, x.eventually, Subtype.ext hx⟩

/-- The translation parameter for simultaneous changes in finitely many central variables. -/
def translation (S : Finset ι) (t : ∀ i : S, Z i) : Subgroup.center H :=
  ⟨q (insert K S t), (hc _).mpr fun i => by
    change (if hi : i ∈ S then (t ⟨i,hi⟩).val else (1 : G i)) ∈ Z i
    split
    · exact (t _).property
    · exact (Z i).one_mem⟩

theorem continuous_translation [∀ i, TopologicalSpace (G i)] [TopologicalSpace H]
    (hq : Continuous q) (S : Finset ι) : Continuous (translation q hc S) :=
  (hq.comp (continuous_insert K S)).subtype_mk _

theorem translate (S : Finset ι) (t : ∀ i : S, Z i) (y : ∀ i, Z i)
    (hy : ∀ᶠ i in cofinite, (y i).val ∈ K i) :
    let x := fun i => if hi : i ∈ S then y i / t ⟨i,hi⟩ else y i
    ∃ hx : ∀ᶠ i in cofinite, (x i).val ∈ K i,
      (translation q hc S t)⁻¹ * lift q hc y hy = lift q hc x hx := by
  intro x
  have hx : ∀ᶠ i in cofinite, (x i).val ∈ K i := by
    filter_upwards [hy, S.finite_toSet.compl_mem_cofinite] with i hi hi'
    simpa only [x, dite_eq_right (show i ∉ S from hi')] using hi
  refine ⟨hx, Subtype.ext ?_⟩
  change (q (insert K S t))⁻¹ * q ⟨fun i => (y i).val, hy⟩ = q ⟨fun i => (x i).val, hx⟩
  erw [← map_inv, ← map_mul]
  apply congrArg q
  apply RestrictedProduct.ext
  intro i
  change (if hi : i ∈ S then (t ⟨i,hi⟩).val else (1 : G i))⁻¹ * (y i).val = (x i).val
  by_cases hi : i ∈ S
  · simp only [x, dite_eq_left hi, div_eq_mul_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    exact Subgroup.mem_center_iff.mp (y i).property _
  · simp only [x, dite_eq_right hi, inv_one, one_mul]

end kpTraceCentreCoordinates

end Langlands.KazhdanPatterson
