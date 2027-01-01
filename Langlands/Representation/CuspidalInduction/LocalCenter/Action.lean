import Langlands.Representation.CuspidalInduction.LocalCenter.Selection
import Langlands.Representation.CuspidalInduction.Central
import Langlands.Representation.Parahoric.Coefficients.Isotypic

/-! A canonical natural projection from a selection, without scalar extension. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact Components
universe uk u
variable {κ : Type uk} [Field κ] {K : Type u} [Group K] [TopologicalSpace K]
  {N M T : S κ K}

theorem Appears.iso (h : Appears M N) (i : M.IsIrreducible) (j : N.IsIrreducible) :
    Nonempty (M ≅ N) := by
  let : M.representation.IsIrreducible := i
  let : N.representation.IsIrreducible := j
  obtain ⟨f,x,nz⟩ := h
  have ne : hom f ≠ 0 := fun eq => nz (by rw [eq]; rfl)
  have bij := (_root_.Representation.IsIrreducible.bijective_or_eq_zero (hom f)).resolve_right ne
  exact ⟨SmoothRep.mkIso ((hom f).ofBijective bij)⟩

namespace Sel
variable [IsTopologicalGroup K] [CompactSpace K] (e : Sel κ K) (uK : InvertibleProOrder κ K)

private theorem split (N : S κ K) (uK : InvertibleProOrder κ K) :
    ∃ P : N ⟶ N, (∀ x, hom P x ∈ part e.keep N) ∧
      ∀ x ∈ part e.keep N, hom P x = x := by
  let W : Subrepresentation N.representation := ⟨part e.keep N, fun g _ h => Components.stable g h⟩
  let i := SmoothRep.subtype N W
  obtain ⟨r,hr⟩ := extend_map uK i (fun _ _ h => Subtype.ext h) (𝟙 _)
  exact ⟨r ≫ i, fun x => (hom r x).property, fun x hx => congrArg Subtype.val (hr ⟨x,hx⟩)⟩

def act (N : S κ K) : Module.End κ N := (hom (e.split N uK).choose).toLinearMap

theorem act_of_keep (ht : e.keep T) (i : T ⟶ N) (x : T) : e.act uK N (hom i x) = hom i x :=
  (e.split N uK).choose_spec.2 _ (include_copy (e.simple ht) ht i x)

theorem act_of_not_keep (hi : T.IsIrreducible) (ht : ¬ e.keep T) (i : T ⟶ N) (x : T) :
    e.act uK N (hom i x) = 0 := by
  by_contra nz
  let : T.representation.IsIrreducible := hi
  let a := i ≫ (e.split N uK).choose
  have ne : hom a ≠ 0 := fun he => nz (show hom a x = 0 by rw [he]; rfl)
  have inj := (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom a)).resolve_right ne
  obtain ⟨r,hr⟩ := extend_map uK a inj (𝟙 _)
  have le : part e.keep N ≤ LinearMap.ker (hom r).toLinearMap := by
    apply least
    intro M irr hm f y
    change hom (f ≫ r) y = 0
    by_contra ny
    obtain ⟨j⟩ := Appears.iso ⟨f ≫ r,y,ny⟩ irr hi
    exact ht (e.iso j hm)
  have hx : hom r (hom a x) = 0 := le ((e.split N uK).choose_spec.1 (hom i x))
  have eq : x = 0 := (hr x).symm.trans hx
  exact nz (by rw [eq,map_zero,map_zero])

def selector : Selector e.keep where
  act := e.act uK
  compatible := by
    intro N M f x
    suffices h : (hom f).toLinearMap.comp (e.act uK N) = (e.act uK M).comp (hom f).toLinearMap from
      LinearMap.congr_fun h x
    apply Components.ext N uK
    intro T hi i y
    change hom f (e.act uK N (hom i y)) = e.act uK M (hom (i ≫ f) y)
    by_cases h : e.keep T
    · rw [e.act_of_keep uK h, e.act_of_keep uK h]
      rfl
    rw [e.act_of_not_keep uK hi h, e.act_of_not_keep uK hi h, map_zero]
  yes T _ h := e.act_of_keep uK h (𝟙 T)
  no T hi h := e.act_of_not_keep uK hi h (𝟙 T)

theorem central (N : S κ K) : Central N.representation (e.act uK N) := by
  apply from_scalar uK
  intro T hi
  by_cases h : e.keep T
  · exact Or.inl (e.act_of_keep uK h)
  exact Or.inr (e.act_of_not_keep uK hi h)

theorem range (N : S κ K) : (e.act uK N).range = part e.keep N :=
  (e.selector uK).range uK N

theorem ker (N : S κ K) : (e.act uK N).ker = part (fun T => ¬ e.keep T) N :=
  (e.selector uK).ker uK N

theorem unique (p : Selector e.keep) (N : S κ K) : e.act uK N = p.act N :=
  (e.selector uK).unique uK p N

theorem range_eq_iSup (N : S κ K) : (e.act uK N).range =
    ⨆ (T : S κ K) (h : e.keep T), (hom (typeProjector uK T (e.simple h) N)).toLinearMap.range := by
  rw [e.range]
  simp_rw [typeProjector_range]
  apply le_antisymm
  · apply least
    intro T _ ht f x
    exact Submodule.mem_iSup_of_mem T (Submodule.mem_iSup_of_mem ht
      (Submodule.mem_iSup_of_mem (hom f) ⟨x,rfl⟩))
  refine iSup_le fun T => iSup_le fun ht => iSup_le fun f => ?_
  rintro _ ⟨x,rfl⟩
  exact include_copy (e.simple ht) ht (ofHom f) x

end Sel
end CuspidalInduction.LocalCenter
