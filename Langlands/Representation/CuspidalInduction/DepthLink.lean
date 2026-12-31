import Langlands.Representation.CuspidalInduction.FlatBlocks
/-! Passage from an incident boundary group to a subgroup at a nearby
point. The nonzero vector is obtained directly using the split injection
and the compatibility of isotypic projectors. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CuspidalInduction.Passage
universe u
variable {G J L H : Type u} [Group G] [Group J] [Group L] [Group H]
    [TopologicalSpace G] [TopologicalSpace J] [TopologicalSpace L] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup J] [CompactSpace J]
    [T2Space G] [TotallyDisconnectedSpace G] [T2Space J] [TotallyDisconnectedSpace J]
    (hJ : InvertibleProOrder κ J) (hH : InvertibleProOrder κ H)
    (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L)
    {ι : L →* G} {ι₂ : H →* J} (D : Parahoric.Pair ι) (E : Parahoric.Pair ι₂)
    (j : J →* G) (hj : Continuous j) (l : H →* L) (hl : Continuous l)
    (comm : ∀ h, j (ι₂ h) = ι (l h))
    (u : E.U.map j ≤ D.U) (q : E.V.map j ≤ D.V)

def depthMap (comm : ∀ h, j (ι₂ h) = ι (l h)) (X : S κ G) :
    (pull l hl).obj ((res D hG).obj X) ⟶ (res E hJ).obj (small j hj X) :=
  ofHom { toLinearMap := forward D E hG hJ j hj X q
          isIntertwining' h := LinearMap.ext (linear_forward D E hG hJ j hj X q l comm h) }

variable
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (p : D.IsProduct) (p' : E.IsProduct) (N : S κ L) (N' : S κ H) (hn' : N'.IsIrreducible)
    (f : N' ⟶ (pull l hl).obj N) (inj : Function.Injective (hom f))

include hH comm u q p p' hn' inj in
theorem change_depth (X : S κ G) (e : (res D hG).obj X ≅ N) :
    ∃ v : X, v ∈ flat hJ E N' (small j hj X) ∧ v ≠ 0 := by
  let a := (pull l hl).mapIso e.symm
  let i := f ≫ a.hom ≫ depthMap hJ hG D E j hj l hl q comm X
  have hi : Function.Injective (hom i) :=
    ((split D E hG hJ j hj X p u q).injective.comp (SmoothRep.equivOfIso a).injective).comp inj
  let _ := nontrivial hn'
  obtain ⟨w,hw⟩ := exists_ne (0 : N')
  have nz : hom i w ≠ 0 := fun h => hw (hi (h.trans (map_zero _).symm))
  exact ⟨(hom i w).val, restriction_image hJ hH E p' N' hn' _ _ (copy i w),
    fun h => nz (Subtype.ext h)⟩

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    (hn : N.IsIrreducible) (X : S κ G)

include hH hL comm u q p p' hn' inj hn in
theorem intersection (M : Subrepresentation X.representation)
    (hm : IsAtom M) (le : M.toSubmodule ≤ flat hG D N X) :
    ∃ v ∈ M, v ∈ flat hJ E N' (small j hj X) ∧ v ≠ 0 := by
  obtain ⟨e⟩ := (label hG hL D p N hn X M hm).mp le
  obtain ⟨v,hv,ne⟩ := change_depth hJ hH hG D E j hj l hl comm u q p p' N N' hn' f inj _ e
  exact ⟨v.val,v.property,map ((pull j hj).map (SmoothRep.subtype X M)) hv,
    fun h => ne (Subtype.ext h)⟩

include hH hL comm u q p p' hn' inj hn in
theorem generation (M : Subrepresentation X.representation)
    (hm : IsAtom M) (le : M.toSubmodule ≤ flat hG D N X) :
    M.toSubmodule = hull X.representation ⊤ (M.toSubmodule ⊓ flat hJ E N' (small j hj X)) := by
  obtain ⟨v,hv,hv',ne⟩ := intersection hJ hH hG hL D E j hj l hl comm u q p p' N N' hn' f inj hn X M hm le
  let W := M.toSubmodule ⊓ flat hJ E N' (small j hj X)
  let Y : Subrepresentation X.representation :=
    ⟨hull X.representation ⊤ W,fun g => hull.stable _ _ _ g (Subgroup.mem_top _)⟩
  have hle : Y ≤ M := hull.minimal _ _ W inf_le_left (fun g _ => M.apply_mem_toSubmodule g)
  have eq : M = Y := by
    by_contra hn
    have h : v ∈ Y := hull.contains _ _ W ⟨hv,hv'⟩
    rw [hm.2 Y (lt_of_le_of_ne hle (Ne.symm hn))] at h
    exact ne ((Submodule.mem_bot κ).mp h)
  exact congrArg Subrepresentation.toSubmodule eq

end CuspidalInduction.Blocks
