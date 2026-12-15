import Langlands.Covering.KazhdanPatterson.KPTraceLocalInsertion

/-! # Inserting a local test in a restricted tensor on a central cover -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Filter Function Set
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction

variable {ι : Type*} [DecidableEq ι] {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {Y : ι → Type*} [∀ i, Group (Y i)] (i : ι) (j : X → Y i) (b : X → ℂ)

/-- Replace the factor at one place by an average of its left translates. -/
def kpTraceInsertAt (u : ∀ w, Y w → ℂ) : ∀ w, Y w → ℂ :=
  update u i (kpTraceInsert ν j b (u i))

omit [DecidableEq ι] in
private theorem split_one (f : ι → ℂ) (hf : HasFiniteMulSupport f) :
    (∏ᶠ w, f w) = f i * ∏ᶠ w ∈ univ \ {i}, f w := by
  rw [← finprod_mem_univ f, ← finprod_mem_mul_sdiff' (subset_univ {i})
    (hf.subset inter_subset_right), finprod_mem_singleton]

open scoped RestrictedProduct
open kpTraceCentreCoordinates

private theorem insert_product {J : ∀ w, Subgroup (Y w)} {H : Type*} [Group H]
    (q : (Πʳ w, [Y w, J w]) →* H) (hq : Surjective q)
    {u : ∀ w, Y w → ℂ} {F T : H → ℂ}
    (h : ∀ᶠ w in cofinite, ∀ k ∈ J w, u w k = 1)
    (hp : ∀ z, F (q z) = ∏ᶠ w, u w (z w))
    (hu : ∀ z, T (q z) = ∏ᶠ w, kpTraceInsertAt ν i j b u w (z w)) :
    T = kpTraceInsert ν (fun x => q (RestrictedProduct.mulSingle J i (j x))) b F := by
  funext y
  obtain ⟨z,rfl⟩ := hq y
  have hf (t : Πʳ w, [Y w, J w]) : HasFiniteMulSupport fun w => u w (t w) := by
    apply eventually_cofinite.mp
    filter_upwards [h,t.eventually] with w hw ht
    exact hw _ ht
  have hf' : HasFiniteMulSupport fun w => kpTraceInsertAt ν i j b u w (z w) := by
    apply eventually_cofinite.mp
    filter_upwards [h,z.eventually,eventually_cofinite_ne i] with w hw hz hn
    rw [kpTraceInsertAt,update_of_ne hn,hw _ hz]
  rw [hu,split_one i _ hf']
  have ht : (∏ᶠ w ∈ univ \ {i}, kpTraceInsertAt ν i j b u w (z w)) =
      ∏ᶠ w ∈ univ \ {i}, u w (z w) := by
    apply finprod_mem_congr rfl
    intro w hw
    rw [kpTraceInsertAt, update_of_ne (show w ≠ i from hw.2)]
  rw [ht,kpTraceInsertAt,update_self,kpTraceInsert,← integral_mul_const,kpTraceInsert]
  apply integral_congr_ae
  filter_upwards with x
  let t := RestrictedProduct.mulSingle J i (j x)
  change _ = b x * F ((q t)⁻¹ * q z)
  rw [← map_inv,← map_mul,hp,split_one i _ (hf (t⁻¹ * z)),
    RestrictedProduct.mul_apply, RestrictedProduct.inv_apply, show t i = j x from
      RestrictedProduct.mulSingle_eq_same _ _ _,mul_assoc]
  congr 2
  apply finprod_mem_congr rfl
  intro w hw
  rw [RestrictedProduct.mul_apply,RestrictedProduct.inv_apply,show t w = 1 from
    RestrictedProduct.mulSingle_eq_of_ne _ _ (show w ≠ i from hw.2), inv_one,one_mul]

theorem kpTraceInsertAt.linear [∀ w, TopologicalSpace (Y w)] {J : ∀ w, Subgroup (Y w)}
    {H : Type*} [Group H] [TopologicalSpace H] (q : (Πʳ w, [Y w, J w]) ≃ₜ* H)
    {u : ∀ w, Y w → ℂ} (h : ∀ᶠ w in cofinite, ∀ k ∈ J w, u w k = 1) :
    linearTensor q (kpTraceInsertAt ν i j b u) =
      kpTraceInsert ν (fun x => q (RestrictedProduct.mulSingle J i (j x))) b (linearTensor q u) :=
  insert_product ν i j b q.toMonoidHom q.surjective h (linearTensor_apply q u) (linearTensor_apply q _)

variable {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] {D : RestrictedProductCocycleData K A}
  {χ : A →* ℂˣ} {u : ∀ w, (D.localCocycle w).Extension → ℂ}
  (j : X → (D.localCocycle i).Extension) (b : X → ℂ)

theorem kpTraceInsertAt.genuine (h : D.IsGenuineLocalFactors χ u) :
    D.IsGenuineLocalFactors χ (kpTraceInsertAt ν i j b u) := by
  constructor
  · intro w a g
    by_cases hw : w = i
    · subst w
      rw [kpTraceInsertAt, update_self, kpTraceInsert, kpTraceInsert, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← mul_assoc, Subgroup.mem_center_iff.mp ((D.localCocycle i).inl_mem_center a),
        mul_assoc,h.genuine,mul_left_comm]
    rw [kpTraceInsertAt,update_of_ne hw,h.genuine]
  filter_upwards [h.eventually_eq_one, eventually_cofinite_ne i] with w hw hn
  rw [kpTraceInsertAt,update_of_ne hn]
  exact hw

variable [Nonempty ι]

set_option maxHeartbeats 1000000 in
theorem kpTraceInsertAt.tensor (h : D.IsGenuineLocalFactors χ u) :
    D.restrictedTensor (kpTraceInsertAt ν i j b u) =
      kpTraceInsert ν (D.localEmbedding i ∘ j) b (D.restrictedTensor u) := by
  exact insert_product (Y := fun w => (D.localCocycle w).Extension) (J := D.liftedLevel)
    ν i j b D.coverMap D.coverMap_surjective h.eventually_eq_one
    h.restrictedTensor_coverMap (kpTraceInsertAt.genuine ν i j b h).restrictedTensor_coverMap

end Langlands.KazhdanPatterson
