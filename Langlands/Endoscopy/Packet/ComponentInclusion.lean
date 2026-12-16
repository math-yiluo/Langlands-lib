import Langlands.Endoscopy.Packet.ComponentProjection

/-! # Inclusion of component quotients after removing pairs -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical
open BlockProjection
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The embedding preserves and reflects isomorphism classes, and the removed
indices contribute zero to the reduced component group. -/
structure BlockInclusion (f : κ ↪ ι) (F : GoodFamily ι) (G : GoodFamily κ) : Prop where
  iso : ∀ j k, F.iso.r (f j) (f k) ↔ G.iso.r j k
  central : z ι - pad f (z κ) ∈ F.relations

namespace BlockInclusion
variable {f : κ ↪ ι} {F : GoodFamily ι} {G : GoodFamily κ}

omit [Fintype ι] in
private theorem pad_center : pad f (z κ) = ∑ i ∈ Finset.univ.map f, e i := by
  simp [pad, z, Finset.sum_map]

private theorem center_sum : z ι = ∑ i : ι, e i := by
  funext i
  simp [z, Finset.sum_apply, e]

theorem of_full (hi : ∀ j k, F.iso.r (f j) (f k) ↔ G.iso.r j k)
    (hf : Finset.univ.map f = Finset.univ) : BlockInclusion f F G := by
  refine ⟨hi,?_⟩
  rw [pad_center, hf, ← center_sum, sub_self]
  exact Submodule.zero_mem _

theorem of_pair (hi : ∀ j k, F.iso.r (f j) (f k) ↔ G.iso.r j k) {i j : ι}
    (hf : Finset.univ.map f = (Finset.univ.erase i).erase j) (hne : i ≠ j)
    (he : F.iso.r i j) : BlockInclusion f F G := by
  refine ⟨hi,?_⟩
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [pad_center, hf, center_sum, ← Finset.add_sum_erase _ e (Finset.mem_univ i),
    ← Finset.add_sum_erase _ e hj, ← add_assoc, add_sub_cancel_right]
  exact Submodule.subset_span ⟨i,j,he,rfl⟩

variable (h : BlockInclusion f F G)
include h

theorem pad_zero : F.centralRelations.mkQ (pad f (z κ)) = 0 := by
  have he : F.centralRelations.mkQ (z ι - pad f (z κ)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (show F.relations ≤ F.centralRelations from le_sup_left) h.central
  rw [map_sub, F.central_zero, zero_sub, neg_eq_zero] at he
  exact he

/-- The linear map sends each retained generator to the same generator in the
larger group, even when another copy of its class was removed. -/
def inclusion : G.Full →ₗ[ZMod 2] F.Full :=
  G.centralRelations.liftQ (F.centralRelations.mkQ.comp (pad f))
    (G.descends _ (by
      intro j k he
      simp only [LinearMap.comp_apply, pad_e]
      exact F.gen_eq ((h.iso j k).mpr he)) h.pad_zero)

theorem inclusion_mkQ (x : A κ) : h.inclusion (G.centralRelations.mkQ x) =
    F.centralRelations.mkQ (pad f x) := rfl

theorem inclusion_gen (j : κ) : h.inclusion (G.gen j) = F.gen (f j) := by
  rw [GoodFamily.gen,h.inclusion_mkQ,pad_e]
  rfl

/-- Extend the inverse on surviving classes by zero on the other classes. -/
theorem left_inverse : ∃ L : F.Full →ₗ[ZMod 2] G.Full, Function.LeftInverse L h.inclusion := by
  let c : κ → F.Class := fun j => F.classOf (f j)
  have hc : Function.FactorsThrough G.gen c := by
    intro j k he
    exact G.gen_eq ((h.iso j k).mp (Quotient.exact he))
  let v : F.Class → G.Full := Function.extend c G.gen 0
  let T : A ι →ₗ[ZMod 2] G.Full := {
    toFun x := ∑ i, x i • v (F.classOf i)
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  have ht (i : ι) : T (e i) = v (F.classOf i) := by simp [T, e, ite_smul]
  have hr (i j : ι) (he : F.iso.r i j) : T (e i) = T (e j) := by
    rw [ht, ht, show F.classOf i = F.classOf j from Quotient.sound he]
  have hp (x : A κ) : T (pad f x) = G.centralRelations.mkQ x := by
    have hv (j : κ) : T (e (f j)) = G.centralRelations.mkQ (e j) := by
      rw [ht]
      exact hc.extend_apply 0 j
    change T (∑ j, x j • e (f j)) = _
    simp_rw [map_sum, map_smul, hv, ← map_smul, ← map_sum]
    exact congrArg G.centralRelations.mkQ (show (∑ j, x j • e j) = x by
      funext j; simp [Finset.sum_apply, e])
  have hrel : F.relations ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,he,rfl⟩
    change T (e i + e j) = 0
    rw [map_add, hr i j he, ← two_smul (R := ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  have hz := LinearMap.mem_ker.mp (hrel h.central)
  rw [map_sub, hp, G.central_zero, sub_zero] at hz
  refine ⟨F.centralRelations.liftQ T (F.descends T hr hz), fun y => ?_⟩
  obtain ⟨x,rfl⟩ := G.centralRelations.mkQ_surjective y
  exact hp x

theorem injective : Function.Injective h.inclusion :=
  (Classical.choose_spec h.left_inverse).injective
/-- A representative constant on classes, such as the indicator of even
Arthur dimension, is recovered after restriction to the surviving indices. -/
theorem inclusion_project (x : A ι) (hx : ∀ i j, F.iso.r i j → x i = x j) :
    h.inclusion (G.centralRelations.mkQ (project f x)) = F.centralRelations.mkQ x := by
  let T : A ι →ₗ[ZMod 2] A ι := {
    toFun y := fun i => y i * x i
    map_add' := by intros; funext; simp [add_mul]
    map_smul' := by intros; funext; simp [mul_assoc] }
  have ht (i : ι) : T (e i) = x i • e i := by
    funext j
    by_cases he : j = i <;> simp [T,e,he]
  have hrel : F.relations ≤ F.relations.comap T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,he,rfl⟩
    change T (e i + e j) ∈ F.relations
    rw [map_add, ht, ht, hx i j he, ← smul_add]
    exact F.relations.smul_mem _ (Submodule.subset_span ⟨i,j,he,rfl⟩)
  have hz : T (z ι) = x := by funext; simp [T,z]
  have hpad : T (pad f (z κ)) = pad f (project f x) := by
    simp [pad,project,z,map_sum,ht]
  have hp : T (z ι - pad f (z κ)) ∈ F.relations := hrel h.central
  rw [map_sub, hz, hpad] at hp
  symm
  rw [h.inclusion_mkQ, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact (show F.relations ≤ F.centralRelations from le_sup_left) hp

omit h in
theorem det_pad (hd : ∀ j, F.dim (f j) = G.dim j) (x : A κ) :
    F.det (pad f x) = G.det x := by
  have he (i : ι) : F.det (e i) = (F.dim i : ZMod 2) := by
    simp [GoodFamily.det, dimParity, e]
  change F.det (∑ j, x j • e (f j)) = _
  simp_rw [map_sum, map_smul, he, hd]
  rfl


end BlockInclusion
end Langlands.Endoscopy.Packet
