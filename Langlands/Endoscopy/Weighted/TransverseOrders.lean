import Langlands.Endoscopy.Weighted.UnramifiedToralReduction
import Langlands.Endoscopy.Weighted.InducedTransverseRoots

/-! # Detecting the transverse pair by products of roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalGalois.Separable

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : BasedDatum}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Both signs of each root occur in the products. The relative order
one for the reduced divisor is therefore order two on the complement. -/
structure ToralPoint.TransverseOrders (Z : ToralPoint D K) (M : Set D.I) : Prop where
  levi : ν (Z.productOn M) = 0
  compl : ν (Z.productOn Mᶜ) = ((2 : ℝ) : WithTop ℝ)

variable {F} {Z : ToralPoint D (SeparableClosure F)} {S M : Set D.I}

namespace ToralPoint

private theorem prod_nonneg {I : Type*} (f : I → K) (s : Finset I)
    (hf : ∀ i, 0 ≤ ν (f i)) : 0 ≤ ν (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, AddValuation.map_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, AddValuation.map_mul]
    exact add_nonneg (hf i) ih

private theorem unit_of_prod {I : Type*} (f : I → K) (s : Finset I)
    (hf : ∀ i, 0 ≤ ν (f i)) (hu : ν (∏ i ∈ s, f i) = 0) (i : I) (hi : i ∈ s) :
    ν (f i) = 0 := by
  classical
  rw [← Finset.mul_prod_erase _ f hi, AddValuation.map_mul] at hu
  exact le_antisymm ((le_add_of_nonneg_right (prod_nonneg f (s.erase i) hf)).trans_eq hu) (hf i)

theorem unit_of_productOn (h : ∀ x, 0 ≤ ν (Z x)) (hu : ν (Z.productOn M) = 0) :
    ∀ i ∈ M, ν (Z (D.datum.root i)) = 0 := by
  let := Fintype.ofFinite M
  intro i hi
  exact unit_of_prod (fun j : M => Z (D.datum.root j.val)) Finset.univ
    (fun _ => h _) hu ⟨i, hi⟩ (Finset.mem_univ _)

theorem unitOutside_iff (h : ∀ x, 0 ≤ ν (Z x)) :
    UnitOutside F Z S ↔ ν (Z.productOn Sᶜ) = 0 :=
  ⟨Z.productOn_compl_unit S, fun hu => unit_of_productOn h hu⟩

private theorem one_le_of_inertia {x : K} (hx : x ∈ inertiaFixedField F)
    (hp : 0 < ν x) : 1 ≤ ν x := by
  by_cases h : x = 0
  · rw [h, AddValuation.map_zero]
    exact le_top
  obtain ⟨n, hn⟩ := exists_int_addValuation_of_mem_inertiaFixedField hx h
  rw [hn, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hp
  rw [hn, ← WithTop.coe_one, WithTop.coe_le_coe]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hp
  exact_mod_cast (show (1 : ℤ) ≤ n by omega)

private theorem pair_orders {a b : WithTop ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (ht : a + (a + b) = ((2 : ℝ) : WithTop ℝ)) : a = 1 ∧ b = 0 := by
  induction a using WithTop.recTopCoe with
  | top => simp at ht
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp at ht
    | coe b =>
      rw [← WithTop.coe_one, WithTop.coe_le_coe] at ha
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at ht
      rw [← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_eq_coe, WithTop.coe_eq_coe]
      constructor <;> linarith

theorem TransverseOrders.exists_transverse (ho : TransverseOrders F Z M)
    (h : ∀ x, 0 ≤ ν (Z x)) (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hs : S ⊆ M) : ∃ i ∉ M, Transverse F Z S i := by
  classical
  obtain ⟨i, hi, hn⟩ : ∃ i ∉ M, ν (Z (D.datum.root i)) ≠ 0 := by
    by_contra! hall
    have he := ho.compl.symm.trans (Z.productOn_compl_unit M hall)
    norm_num at he
  have hn' : D.datum.reflectionPerm i i ∉ M := by
    intro hm
    have hz := unit_of_productOn h ho.levi _ hm
    rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg,
      AddValuation.map_neg] at hz
    exact hn hz
  let J := (Mᶜ : Set D.I)
  let := Fintype.ofFinite J
  let a : J := ⟨i, hi⟩
  let b : J := ⟨D.datum.reflectionPerm i i, hn'⟩
  let f (j : J) := Z (D.datum.root j.val)
  have hf (j : J) : 0 ≤ ν (f j) := h _
  have hba : b ≠ a := by
    intro he
    have he' : D.datum.reflectionPerm i i = i := congrArg Subtype.val he
    have hp := D.datum.pairing_reflectionPerm_self_left i i
    rw [he', D.datum.pairing_same] at hp
    norm_num at hp
  have hb := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
  have hab : ν (f b) = ν (f a) := by
    change ν (Z (D.datum.root (D.datum.reflectionPerm i i))) = ν (Z (D.datum.root i))
    rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg,
      AddValuation.map_neg]
  have ht : ν (∏ j, f j) = ((2 : ℝ) : WithTop ℝ) := ho.compl
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a), ← Finset.mul_prod_erase _ f hb,
    AddValuation.map_mul, AddValuation.map_mul, hab] at ht
  have ha : 1 ≤ ν (f a) := one_le_of_inertia (hu _) (lt_of_le_of_ne (hf a) hn.symm)
  obtain ⟨hsimple, hrest⟩ := pair_orders ha (prod_nonneg f _ hf) ht
  refine ⟨i, hi, fun h' => hi (hs h'), hsimple, ?_⟩
  intro j _ hji hjb
  by_cases hj : j ∈ M
  · exact unit_of_productOn h ho.levi j hj
  apply unit_of_prod f _ hf hrest ⟨j, hj⟩
  exact Finset.mem_erase.mpr ⟨fun e => hjb (congrArg Subtype.val e),
    Finset.mem_erase.mpr ⟨fun e => hji (congrArg Subtype.val e), Finset.mem_univ _⟩⟩

end ToralPoint

namespace RootInduction
variable {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  (E : RootInduction ρ σ S M)

include E in
theorem levi_reflects (i : D.I) (hi : i ∈ M) (j : D.I) :
    D.datum.reflectionPerm i j ∈ M ↔ j ∈ M := by
  obtain ⟨y, hy⟩ := E.levi.1
  rw [hy] at hi ⊢
  simp only [Set.mem_ofPred_eq] at hi ⊢
  rw [D.datum.root_reflectionPerm, D.datum.reflection_apply, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, hi, smul_zero, sub_zero]

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {b : RegularParameter π ρ S}

include E in
theorem unramified_of_order_zero (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (ho : ν (Z.productOn M) = 0) : ∀ x, Z x ∈ inertiaFixedField F := by
  have h := (b.integral_iff hz).mp hb
  have hz' := E.projects b Z hz
  exact RegularParameter.unramified_of_unit_roots p hw
    (fun i hi j hj => (E.levi_reflects i hi j).mpr hj) hz'
    (((E.image b).integral_iff hz').mpr h) (ToralPoint.unit_of_productOn h ho)

include E in
theorem transverse_of_orders (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (ho : ToralPoint.TransverseOrders F Z M) : ∃ i ∉ M, ToralPoint.Transverse F Z S i :=
  ho.exists_transverse ((b.integral_iff hz).mp hb)
    (E.unramified_of_order_zero p hw hz hb ho.levi) E.subset

end RootInduction
end Langlands.Endoscopy.Weighted
