import Langlands.Endoscopy.Weighted.PositiveToralFibre
import Langlands.Endoscopy.Weighted.DiagonalInduction

/-! # The two simple root order patterns in a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalGalois.Separable CentralProjection

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Exactly the indicated root and its opposite have positive order on `M`. -/
structure ToralPoint.OnePair (Z : ToralPoint D K) (M : Set D.I) (i : D.I) (d : ℝ) : Prop where
  mem : i ∈ M
  opposite : D.datum.reflectionPerm i i ∈ M
  pos : 0 < d
  order : ν (Z (D.datum.root i)) = (d : WithTop ℝ)
  unit : ∀ j ∈ M, j ≠ i → j ≠ D.datum.reflectionPerm i i → ν (Z (D.datum.root j)) = 0

variable {F} {Z : ToralPoint D (SeparableClosure F)} {S M : Set D.I} {i : D.I} {d : ℝ}

namespace ToralPoint

open private ToralPoint.prod_nonneg ToralPoint.unit_of_prod ToralPoint.one_le_of_inertia
  from Langlands.Endoscopy.Weighted.TransverseOrders

theorem OnePair.opposite_order (h : OnePair F Z M i d) :
    ν (Z (D.datum.root (D.datum.reflectionPerm i i))) = (d : WithTop ℝ) := by
  rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg,
    AddValuation.map_neg, h.order]

private theorem exists_pos (h : ∀ x, 0 ≤ ν (Z x)) (ho : ν (Z.productOn M) ≠ 0) :
    ∃ j ∈ M, 0 < ν (Z (D.datum.root j)) := by
  by_contra! hn
  apply ho
  have hu := Z.productOn_compl_unit Mᶜ (F := F) (fun j hj =>
    le_antisymm (hn j (not_not.mp hj)) (h _))
  rwa [compl_compl] at hu

private theorem exact_order {a b : WithTop ℝ} (ha : (d : WithTop ℝ) ≤ a) (hb : 0 ≤ b)
    (ht : a + (a + b) = ((d + d : ℝ) : WithTop ℝ)) : a = d ∧ b = 0 := by
  cases a with
  | top => simp only [WithTop.top_add, WithTop.add_top, WithTop.top_ne_coe] at ht
  | coe a =>
    cases b with
    | top => simp only [WithTop.add_top, WithTop.top_ne_coe] at ht
    | coe b =>
      rw [WithTop.coe_le_coe] at ha
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hb
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at ht
      rw [← WithTop.coe_zero, WithTop.coe_eq_coe, WithTop.coe_eq_coe]
      constructor <;> linarith

private theorem onePair_of_bound (h : ∀ x, 0 ≤ ν (Z x))
    (hi : i ∈ M) (hn : D.datum.reflectionPerm i i ∈ M) (hd : 0 < d)
    (hl : (d : WithTop ℝ) ≤ ν (Z (D.datum.root i)))
    (ho : ν (Z.productOn M) = ((d + d : ℝ) : WithTop ℝ)) : OnePair F Z M i d := by
  classical
  let := Fintype.ofFinite M
  let a : M := ⟨i, hi⟩
  let b : M := ⟨D.datum.reflectionPerm i i, hn⟩
  let f (j : M) := Z (D.datum.root j.val)
  have hf (j : M) : 0 ≤ ν (f j) := h _
  have hba : b ≠ a := by
    intro he
    have he' : D.datum.reflectionPerm i i = i := congrArg Subtype.val he
    have hp := D.datum.pairing_reflectionPerm_self_left i i
    rw [he', D.datum.pairing_same] at hp
    norm_num at hp
  have hb := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
  have hab : ν (f b) = ν (f a) := by
    change ν (Z (D.datum.root (D.datum.reflectionPerm i i))) = ν (Z (D.datum.root i))
    rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, map_neg, AddValuation.map_neg]
  change ν (∏ j, f j) = _ at ho
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ a), ← Finset.mul_prod_erase _ f hb,
    AddValuation.map_mul, AddValuation.map_mul, hab] at ho
  obtain ⟨he, hr⟩ := exact_order hl (ToralPoint.prod_nonneg f _ hf) ho
  refine ⟨hi, hn, hd, he, fun j hj hji hjn => ?_⟩
  apply ToralPoint.unit_of_prod f _ hf hr ⟨j, hj⟩
  exact Finset.mem_erase.mpr ⟨fun e => hjn (congrArg Subtype.val e),
    Finset.mem_erase.mpr ⟨fun e => hji (congrArg Subtype.val e), Finset.mem_univ _⟩⟩

theorem onePair_of_unramified (h : ∀ x, 0 ≤ ν (Z x)) (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hr : ∀ j ∈ M, D.datum.reflectionPerm j j ∈ M)
    (ho : ν (Z.productOn M) = ((2 : ℝ) : WithTop ℝ)) : ∃ i, OnePair F Z M i 1 := by
  obtain ⟨i, hi, hp⟩ := exists_pos h (show ν (Z.productOn M) ≠ 0 by rw [ho]; norm_num)
  refine ⟨i, onePair_of_bound h hi (hr i hi) zero_lt_one ?_ ?_⟩
  · exact ToralPoint.one_le_of_inertia (hu _) hp
  · rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact ho

end ToralPoint

variable {Γ : Type v} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
    {Δ : Type w} [Group Δ] [Finite Δ] {π : UnramifiedQuotient F Δ}
    {τ : Δ →* D.datum.Aut} {b : RegularParameter π τ S}

namespace RootInduction
variable (E : RootInduction ρ σ S M)

include E in
/-- For orders `(1,1)` the pair lies inside the inducing subsystem. -/
theorem onePair_of_one (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (hs : ν (Z.productOn S) = 1) (hm : ν (Z.productOn M) = 1) :
    ∃ i ∈ S, ToralPoint.OnePair F Z M i (1/2) := by
  have h := (b.integral_iff hz).mp hb
  obtain ⟨i, hi, hp⟩ := ToralPoint.exists_pos h (show ν (Z.productOn S) ≠ 0 by rw [hs]; exact one_ne_zero)
  have hl := RegularParameter.PositiveFibre.character_bound E.endoscopicChart p hw hb
    (a := D.datum.root i) ⟨Z, hz, hp⟩ hs
  exact ⟨i, hi, ToralPoint.onePair_of_bound h (E.subset hi)
    (E.subset (E.endoscopic_closed.reflect i hi i hi)) (by norm_num) hl (by norm_num; exact hm)⟩

include E in
/-- For orders `(0,2)` the vector is unramified and the pair is outside the
inducing subsystem. -/
theorem onePair_of_two (p : ℕ) [Fact p.Prime] [CharP F p]
    (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hz : toralOrbit S Z = b.val) (hb : b.Integral)
    (hs : ν (Z.productOn S) = 0) (hm : ν (Z.productOn M) = ((2 : ℝ) : WithTop ℝ)) :
    (∀ x, Z x ∈ inertiaFixedField F) ∧ ∃ i ∉ S, ToralPoint.OnePair F Z M i 1 := by
  have h := (b.integral_iff hz).mp hb
  have ht := ToralPoint.unit_of_productOn h hs
  have hu := RegularParameter.unramified_of_unit_roots p hw E.endoscopic_closed.reflect hz hb ht
  obtain ⟨i, hi⟩ := ToralPoint.onePair_of_unramified h hu
    (fun j hj => (E.levi_reflects j hj j).mpr hj) hm
  refine ⟨hu, i, ?_, hi⟩
  intro hS
  have he := hi.order.symm.trans (ht i hS)
  norm_num at he

end RootInduction

/-- Restrict a pair lying in the inducing subsystem to its copy in the
induced root datum. -/
theorem InducedDatum.restrict_onePair {R : Node S} (B : InducedDatum ρ R)
    (hs : S ⊆ M) (ht : ToralPoint.OnePair F Z M i d) (hi : i ∈ S)
    (hn : D.datum.reflectionPerm i i ∈ S) :
    ∃ j : B.H.I, (B.index j).val = i ∧
      ToralPoint.OnePair F (Z.comp B.restrict.e.toLinearMap) B.T j d := by
  obtain ⟨j, hj⟩ := B.index.surjective ⟨i, R.property hi⟩
  have he : (B.index j).val = i := congrArg Subtype.val hj
  subst i
  refine ⟨j, rfl, (B.roots j).mpr hi, (B.roots _).mpr ?_, ht.pos, ?_, ?_⟩
  · rw [B.index_opposite]
    exact hn
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
    exact ht.order
  · intro k hk hkj hkn
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, B.root]
    refine ht.unit _ (hs ((B.roots k).mp hk)) ?_ ?_
    · exact fun h => hkj (B.index.injective (Subtype.ext h))
    · rw [← B.index_opposite]
      exact fun h => hkn (B.index.injective (Subtype.ext h))

end Langlands.Endoscopy.Weighted
