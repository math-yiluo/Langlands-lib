import Langlands.Endoscopy.Packet.CoTempered

/-! # Component group projections under shortening and deletion of blocks -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace GoodFamily
variable (F : GoodFamily ι) (G : GoodFamily κ)

/-- The class of an occurrence generator in the common component quotient. -/
def gen (i : ι) : F.Full := F.centralRelations.mkQ (e i)

theorem gen_eq {i j : ι} (h : F.iso.r i j) : F.gen i = F.gen j := by
  apply sub_eq_zero.mp
  rw [gen, gen, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply (show F.relations ≤ F.centralRelations from le_sup_left)
  refine Submodule.subset_span ⟨i,j,h,?_⟩
  funext k
  simp [sub_eq_add_neg, CharTwo.neg_eq]

theorem central_zero : F.centralRelations.mkQ (z ι) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (show Submodule.span (ZMod 2) {z ι} ≤ F.centralRelations from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _))

theorem descends {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (L : A ι →ₗ[ZMod 2] M)
    (h : ∀ i j, F.iso.r i j → L (e i) = L (e j)) (hz : L (z ι) = 0) :
    F.centralRelations ≤ LinearMap.ker L := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,he,rfl⟩
    change L (e i + e j) = 0
    rw [map_add, h i j he, ← two_smul (R := ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = z ι)
    exact hz

end GoodFamily

namespace BlockProjection
variable (f : κ ↪ ι)

/-- The new occurrences are indexed by a subset of the old ones. A shortened
block retains its index even if its new label agrees with another block. -/
def project : A ι →ₗ[ZMod 2] A κ where
  toFun x := fun j => x (f j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insert zero in every deleted coordinate, before taking component quotients. -/
def pad : A κ →ₗ[ZMod 2] A ι where
  toFun x := ∑ j, x j • e (f j)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

omit [Fintype ι] in
theorem pad_e (j : κ) : pad f (e j) = e (f j) := by simp [pad, e, ite_smul]

omit [Fintype ι] [Fintype κ] in
theorem project_e (j : κ) : project f (e (f j)) = e j := by
  funext k
  simp [project,e,f.injective.eq_iff]

omit [Fintype ι] [Fintype κ] in
theorem project_missing {i : ι} (h : i ∉ Set.range f) : project f (e i) = 0 := by
  funext k
  exact ite_eq_right (fun hk => h ⟨k,hk⟩)

omit [Fintype ι] in
theorem project_pad (x : A κ) : project f (pad f x) = x := by
  change project f (∑ j, x j • e (f j)) = x
  rw [map_sum]
  simp only [map_smul,project_e]
  funext j
  simp [Finset.sum_apply,e]

variable (F : GoodFamily ι) (G : GoodFamily κ)

/-- The projection sends each old isomorphism class to a single class in the
new component quotient, possibly zero. -/
def Respects : Prop := ∀ i j, F.iso.r i j →
  G.centralRelations.mkQ (project f (e i)) = G.centralRelations.mkQ (project f (e j))

theorem respects_of_discrete (hd : ∀ i j, F.iso.r i j → i = j) : Respects f F G := by
  intro i j h
  rw [hd i j h]

variable {f F G}

/-- The map on the full component quotients induced by the projection. -/
def Respects.quotient (h : Respects f F G) : F.Full →ₗ[ZMod 2] G.Full :=
  F.centralRelations.liftQ (G.centralRelations.mkQ.comp (project f))
    (F.descends _ h G.central_zero)

theorem Respects.quotient_mkQ (h : Respects f F G) (x : A ι) :
    h.quotient (F.centralRelations.mkQ x) = G.centralRelations.mkQ (project f x) := rfl

theorem Respects.quotient_gen (h : Respects f F G) (j : κ) :
    h.quotient (F.gen (f j)) = G.gen j := by rw [GoodFamily.gen, h.quotient_mkQ, project_e]; rfl

theorem Respects.quotient_missing (h : Respects f F G) {i : ι} (hi : i ∉ Set.range f) :
    h.quotient (F.gen i) = 0 := by
  rw [GoodFamily.gen, h.quotient_mkQ, project_missing f hi, map_zero]

theorem Respects.surjective (h : Respects f F G) : Function.Surjective h.quotient := by
  intro y
  obtain ⟨x,rfl⟩ := G.centralRelations.mkQ_surjective y
  exact ⟨F.centralRelations.mkQ (pad f x), by rw [h.quotient_mkQ,project_pad]⟩

end BlockProjection
end Langlands.Endoscopy.Packet
