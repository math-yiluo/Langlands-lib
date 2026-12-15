import Langlands.Covering.KazhdanPatterson.KPTraceTensorInsertion

/-! # Ordered products of local insertions -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Filter Function Set
open scoped Pointwise RestrictedProduct
open kpTraceCentreCoordinates
attribute [local instance] trivialCoefficientAction

variable {Y : Type*} [Group Y]

theorem kpTraceInsert.test {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν] {j : X → Y} {b : X → ℂ}
    (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b)
    {k : Y → ℂ} (hk : Continuous k) (hK : HasCompactSupport k) :
    Continuous (kpTraceInsert ν j b k) ∧ HasCompactSupport (kpTraceInsert ν j b k) := by
  constructor
  · apply continuousOn_univ.mp
    unfold kpTraceInsert
    apply continuousOn_integral_of_compact_support hB.isCompact
    · exact ((hb.comp continuous_snd).mul
        (hk.comp ((hj.comp continuous_snd).inv.mul continuous_fst))).continuousOn
    intro g x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  apply HasCompactSupport.of_support_subset_isCompact ((hB.isCompact.image hj).mul hK.isCompact)
  intro g hg
  obtain ⟨x,hx⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ x, b x * k ((j x)⁻¹ * g) ∂ν) ≠ 0 from hg)
  obtain ⟨hx,hg'⟩ := mul_ne_zero_iff.mp hx
  exact ⟨j x,⟨x,subset_closure hx,rfl⟩,_,subset_closure hg',mul_inv_cancel_left _ _⟩

variable {W : Type*} {X : W → Type*} [∀ w, MeasurableSpace (X w)]
  (ν : ∀ w, Measure (X w)) (j : ∀ w, X w → Y) (b : ∀ w, X w → ℂ)

/-- Average translates in list order, so the rightmost letter acts first. -/
def kpTraceInsertWord (l : List W) (k : Y → ℂ) : Y → ℂ :=
  l.foldr (fun w => kpTraceInsert (ν w) (j w) (b w)) k

section Coordinates
variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  (i : W → ι) (a : ∀ w, X w → G (i w)) (b : ∀ w, X w → ℂ)

/-- Apply the successive local convolutions directly to the family of factors. -/
def kpTraceInsertWordAt (l : List W) (u : ∀ v, G v → ℂ) : ∀ v, G v → ℂ :=
  l.foldr (fun w => kpTraceInsertAt (ν w) (i w) (a w) (b w)) u

theorem kpTraceInsertWordAt.away (l : List W) (u : ∀ v, G v → ℂ) (v : ι)
    (hv : ∀ w ∈ l, v ≠ i w) : kpTraceInsertWordAt ν i a b l u v = u v := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change kpTraceInsertAt (ν w) (i w) (a w) (b w) (kpTraceInsertWordAt ν i a b l u) v = _
    rw [kpTraceInsertAt,update_of_ne (hv w List.mem_cons_self)]
    exact ih (fun t ht => hv t (List.mem_cons_of_mem w ht))

theorem kpTraceInsertWordAt.linear [∀ v, TopologicalSpace (G v)] [TopologicalSpace Y]
    {J : ∀ v, Subgroup (G v)} (q : (Πʳ v, [G v, J v]) ≃ₜ* Y)
    {u : ∀ v, G v → ℂ} (h : ∀ᶠ v in cofinite, ∀ k ∈ J v, u v k = 1) (l : List W) :
    linearTensor q (kpTraceInsertWordAt ν i a b l u) =
      kpTraceInsertWord ν (fun w x => q (RestrictedProduct.mulSingle J (i w) (a w x))) b l
        (linearTensor q u) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have ht : ∀ᶠ v in cofinite, ∀ k ∈ J v, kpTraceInsertWordAt ν i a b l u v k = 1 := by
      filter_upwards [h,(l.finite_toSet.image i).compl_mem_cofinite] with v hv hn
      rw [kpTraceInsertWordAt.away _ _ _ _ _ _ _ (fun t ht he => hn ⟨t,ht,he.symm⟩)]
      exact hv
    rw [show kpTraceInsertWordAt ν i a b (w :: l) u =
      kpTraceInsertAt (ν w) (i w) (a w) (b w) (kpTraceInsertWordAt ν i a b l u) from rfl,
      kpTraceInsertAt.linear _ _ _ _ q ht, ih]
    rfl

variable {J : ∀ v, Subgroup (G v)} {A : Type*} [CommGroup A]
  {D : RestrictedProductCocycleData J A} {χ : A →* ℂˣ}
  {u : ∀ v, (D.localCocycle v).Extension → ℂ}
  (a : ∀ w, X w → (D.localCocycle (i w)).Extension) (b : ∀ w, X w → ℂ)

theorem kpTraceInsertWordAt.genuine (h : D.IsGenuineLocalFactors χ u) (l : List W) :
    D.IsGenuineLocalFactors χ (kpTraceInsertWordAt ν i a b l u) := by
  induction l with
  | nil => exact h
  | cons w l ih => exact kpTraceInsertAt.genuine (ν w) (i w) (a w) (b w) ih

set_option maxHeartbeats 1200000 in
theorem kpTraceInsertWordAt.tensor [Nonempty ι] (h : D.IsGenuineLocalFactors χ u) (l : List W) :
    D.restrictedTensor (kpTraceInsertWordAt ν i a b l u) =
      kpTraceInsertWord ν (fun w => D.localEmbedding (i w) ∘ a w) b l (D.restrictedTensor u) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    exact (kpTraceInsertAt.tensor (ν w) (i w) (a w) (b w)
      (kpTraceInsertWordAt.genuine ν i a b h l)).trans
      (congrArg (kpTraceInsert (ν w) (D.localEmbedding (i w) ∘ a w) (b w)) ih)
end Coordinates

variable [∀ w, TopologicalSpace (X w)] [∀ w, BorelSpace (X w)]
  [∀ w, IsFiniteMeasureOnCompacts (ν w)] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
  {j : ∀ w, X w → Y} {b : ∀ w, X w → ℂ}
  (hj : ∀ w, Continuous (j w)) (hb : ∀ w, Continuous (b w)) (hB : ∀ w, HasCompactSupport (b w))
  {k : Y → ℂ} (hk : Continuous k) (hK : HasCompactSupport k)

include hj hb hB hk hK in
theorem kpTraceInsertWord.test (l : List W) :
    Continuous (kpTraceInsertWord ν j b l k) ∧ HasCompactSupport (kpTraceInsertWord ν j b l k) := by
  induction l with
  | nil => exact ⟨hk,hK⟩
  | cons w l ih => exact kpTraceInsert.test (ν w) (hj w) (hb w) (hB w) ih.1 ih.2

end Langlands.KazhdanPatterson
