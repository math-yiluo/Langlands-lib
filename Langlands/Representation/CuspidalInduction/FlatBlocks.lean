import Langlands.Representation.Parahoric.Coefficients.StagesInd
import Langlands.Representation.CuspidalInduction.Blocks
/-! The flat isotypic space and the single-average lemma. All functors,
subobjects and averages in this file are the actual compact ones. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G L H : Type u} [Group G] [Group L] [Group H]
    [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L)
    {ι : L →* G} {ι₂ : H →* L} (D F : Parahoric.Pair ι) (A : Parahoric.Pair ι₂)
    (p : D.IsProduct) (N : S κ L) (hi : N.IsIrreducible) (X : S κ G)

def flat := block ((ind D hG).obj N) X

include hL p in
theorem compatible (h : D.Compatible F) (q : F.IsProduct) :
    flat hG D N X = flat hG F N X := change ((changeInd D F hG hL p q h).app N) X

theorem on_subflat [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (hH : InvertibleProOrder κ H) (M : S κ H) : flat hG (D.stages A) M X = flat hG D ((ind A hL).obj M) X :=
  change ((stagesInd D A hG hL hH).app M).symm X

include p hi hL in
theorem recovery (M : S κ G) (simple : M.IsIrreducible) :
    Nonempty ((ind D hG).obj N ≅ M) ↔ Nonempty ((res D hG).obj M ≅ N) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(res D hG).mapIso e.symm ≪≫ (resIndIso D hG hL p).app N⟩
  rintro ⟨e⟩
  let _ := nontrivial hi
  let _ : Nontrivial ((res D hG).obj M) := (SmoothRep.equivOfIso e).symm.injective.nontrivial
  exact ⟨(ind D hG).mapIso e.symm ≪≫ recoveryIso D hG hL p M simple⟩

include p hi hL in
theorem label (M : Subrepresentation X.representation) (simple : IsAtom M) :
    M.toSubmodule ≤ flat hG D N X ↔ Nonempty ((res D hG).obj (X.subrepresentation M) ≅ N) :=
  (atom_iff hG (ind_irreducible D hG hL p N hi) M simple).trans
    (recovery hG hL D p N hi _ (Components.simple_piece X M simple))

include p hi hL in
theorem pure : flat hG D N X ≤ Components.purePart D hG X := by
  have h : Nontrivial ((res D hG).obj ((ind D hG).obj N)) :=
    (nontrivial_res_iff_ind D hG hL p _ (ind_irreducible D hG hL p N hi)).mpr ⟨N,hi,⟨Iso.refl _⟩⟩
  exact least fun f v => Components.include_copy (ind_irreducible D hG hL p N hi) h f v

include p hi hL in
theorem restriction_image (y : (res D hG).obj X) (h : y ∈ block N ((res D hG).obj X)) :
    y.val ∈ flat hG D N X := by
  rw [← projector hL hi,← res_typeProjector D hG hL p N hi X] at h
  obtain ⟨x,rfl⟩ := h
  unfold flat
  rw [← projector hG (ind_irreducible D hG hL p N hi)]
  exact ⟨x.val,rfl⟩

/- This only requires membership in the whole isotypic space of the
Levi restriction. The opposite radical acts trivially on the given vector. -/
include p hi hL in
theorem average_in (v : X) (t : v ∈ block N ((pull ι D.cont).obj X))
    (fixed : v ∈ fixedVectors X.representation D.V) :
    avg hG X D.U v ∈ flat hG D N X ⊓ fixedVectors X.representation D.U := by
  have h := restriction_image hG hL D p N hi X _ (map (project D hG X) t)
  rw [project_val D hG,avg_id hG X D.V (x := v) (fun g hg => fixed ⟨g,hg⟩)] at h
  exact ⟨h,fun g => avg_fixed hG X D.U g.property _⟩

end CuspidalInduction.Blocks
