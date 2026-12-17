import Langlands.Covering.KazhdanPatterson.KPJointOpenProduct
import Langlands.GroupTheory.RestrictedProductLocalCharts

/-! # Selected and outside coordinates of a restricted product -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open Filter
open scoped RestrictedProduct Classical

section
variable {I J : Type} {A : I ⊕ J → Type} [∀ i, Group (A i)] (L : ∀ i, Subgroup (A i))
    (V : Finset I) {B : V → Type} [∀ v, Group (B v)] (e : ∀ v, B v ≃* A (.inl v.val))

/-- The product of the outside levels on the first summand. -/
abbrev kpJointTail := ∀ w : {i // i ∉ V}, L (.inl w.val)

local notation "U" => kpJointTail L V
local notation "G" => (∀ v, B v)
local notation "R" => (Πʳ i, [A i, L i])

private def jointCoord (z : U × G) : ∀ i, A i
  | .inl i => if h : i ∈ V then e ⟨i,h⟩ (z.2 ⟨i,h⟩) else (z.1 ⟨i,h⟩).val
  | .inr _ => 1

private theorem jointCoord_mem (z : U × G) (i : I ⊕ J)
    (h : i ∉ Sum.inl '' (V : Set I)) : jointCoord L V e z i ∈ L i := by
  cases i with
  | inr j => exact (L _).one_mem
  | inl i =>
    have hi : i ∉ V := fun hi => h ⟨i,hi,rfl⟩
    rw [jointCoord, dite_eq_right hi]
    exact (z.1 ⟨i,hi⟩).property

/-- Assemble the selected and outside entries, with identity on the second summand. -/
def kpJointCoordinates : U × G →* R where
  toFun z := ⟨jointCoord L V e z, Filter.mem_of_superset (V.finite_toSet.image Sum.inl).compl_mem_cofinite
    (jointCoord_mem L V e z)⟩
  map_one' := by
    apply RestrictedProduct.ext
    rintro (i|j)
    · change jointCoord L V e 1 (.inl i) = 1
      rw [jointCoord]; split
      · exact map_one _
      · rfl
    · rfl
  map_mul' x y := by
    apply RestrictedProduct.ext
    rintro (i|j)
    · change jointCoord L V e (x*y) (.inl i) = jointCoord L V e x (.inl i) * jointCoord L V e y (.inl i)
      simp only [jointCoord]
      split
      · exact map_mul _ _ _
      · rfl
    · exact (one_mul _).symm

namespace kpJointCoordinates
local notation "q" => kpJointCoordinates L V e

theorem inside (z : U × G) (v : V) : q z (.inl v.val) = e v (z.2 v) :=
  dite_eq_left v.property

theorem outside (z : U × G) (w : {i // i ∉ V}) : q z (.inl w.val) = (z.1 w).val :=
  dite_eq_right w.property

theorem inr (z : U × G) (j : J) : q z (.inr j) = 1 := rfl

theorem single (v : V) (x : B v) :
    q (1,Pi.mulSingle v x) = RestrictedProduct.mulSingle L (.inl v.val) (e v x) := by
  apply RestrictedProduct.ext
  rintro (i|j)
  · by_cases hi : i ∈ V
    · let t : V := ⟨i,hi⟩
      change q _ (.inl t.val) = _
      rw [inside]
      by_cases h : t = v
      · subst v; simp [t]
      · dsimp only
        rw [Pi.mulSingle_eq_of_ne h, map_one, RestrictedProduct.mulSingle_eq_of_ne _ _
          (show Sum.inl i ≠ (Sum.inl v.val : I ⊕ J) from fun h' => h (Subtype.ext (Sum.inl.inj h')))]
    · rw [outside L V e _ ⟨i,hi⟩, RestrictedProduct.mulSingle_eq_of_ne _ _
        (show Sum.inl i ≠ (Sum.inl v.val : I ⊕ J) from fun h' => hi ((Sum.inl.inj h').symm ▸ v.property))]
      rfl
  · exact (RestrictedProduct.mulSingle_eq_of_ne L _ (by simp : (Sum.inr j : I ⊕ J) ≠ .inl v.val)).symm

theorem tail_single (w : {i // i ∉ V}) (x : L (.inl w.val)) :
    q (Pi.mulSingle w x,1) = RestrictedProduct.mulSingle L (.inl w.val) x.val := by
  apply RestrictedProduct.ext
  rintro (i|j)
  · by_cases hi : i ∈ V
    · rw [inside L V e _ ⟨i,hi⟩, RestrictedProduct.mulSingle_eq_of_ne _ _
        (show Sum.inl i ≠ (Sum.inl w.val : I ⊕ J) from fun h' => w.property (Sum.inl.inj h' ▸ hi))]
      exact map_one _
    · let t : {i // i ∉ V} := ⟨i,hi⟩
      change q _ (.inl t.val) = _
      rw [outside]
      by_cases h : t = w
      · subst w; simp [t]
      · dsimp only
        rw [Pi.mulSingle_eq_of_ne h, RestrictedProduct.mulSingle_eq_of_ne _ _
          (show Sum.inl i ≠ (Sum.inl w.val : I ⊕ J) from fun h' => h (Subtype.ext (Sum.inl.inj h')))]
        rfl
  · exact (RestrictedProduct.mulSingle_eq_of_ne L _ (by simp : (Sum.inr j : I ⊕ J) ≠ .inl w.val)).symm

theorem exists_apply (x : R) (ho : ∀ i, i ∉ V → x (.inl i) ∈ L (.inl i)) :
    ∃ z : U × G, ∀ i, q z (.inl i) = x (.inl i) := by
  refine ⟨(fun w => ⟨x (.inl w.val),ho w.val w.property⟩,fun v => (e v).symm (x (.inl v.val))), ?_⟩
  intro i
  by_cases hi : i ∈ V
  · rw [inside L V e _ ⟨i,hi⟩]; exact (e ⟨i,hi⟩).apply_symm_apply _
  · exact outside L V e _ ⟨i,hi⟩

variable [∀ i, TopologicalSpace (A i)] [∀ v, TopologicalSpace (B v)]

theorem continuous (he : ∀ v, Continuous (e v)) : Continuous q := by
  let T := (Sum.inl '' (V : Set I) : Set (I ⊕ J))ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (V.finite_toSet.image Sum.inl).compl_mem_cofinite
  let f (z : U × G) : Πʳ i, [A i, L i]_[𝓟 T] :=
    ⟨jointCoord L V e z, eventually_principal.mpr (jointCoord_mem L V e z)⟩
  have hf : Continuous f := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    rintro (i|j)
    · change Continuous (fun z => jointCoord L V e z (.inl i))
      by_cases hi : i ∈ V
      · simp only [jointCoord, dite_eq_left hi]
        exact (he _).comp ((continuous_apply _).comp continuous_snd)
      · simp only [jointCoord, dite_eq_right hi]
        exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
    · exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hT).comp hf

end kpJointCoordinates
end

/-- Properness follows from proper local projections recovering each of the
noncompact coordinates, since the remaining factor is compact. -/
theorem kpJointOpenProduct.proper_of_coordinates {S : Type} {U Y : Type} {G Z : S → Type}
    [TopologicalSpace U] [CompactSpace U] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (Z i)]
    {q : U × (∀ i, G i) → Y} (hq : Continuous q) (p : ∀ i, G i → Z i)
    (hp : ∀ i, IsProperMap (p i)) (a : ∀ i, Y → Z i) (ha : ∀ i, Continuous (a i))
    (h : ∀ z i, a i (q z) = p i (z.2 i)) : IsProperMap q := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hq, ?_⟩
  intro K hK
  have hc := isCompact_pi_infinite (fun i => (hp i).isCompact_preimage (hK.image (ha i)))
  refine (isCompact_univ.prod hc).of_isClosed_subset (hK.isClosed.preimage hq) ?_
  exact fun z hz => ⟨Set.mem_univ _, fun i => ⟨q z,hz,h z i⟩⟩

end Langlands.KazhdanPatterson
