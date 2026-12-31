import Langlands.Representation.Parahoric.Coefficients.Isotypic
import Langlands.Representation.CuspidalInduction.Atomic
import Langlands.Representation.CuspidalInduction.Directions
import Langlands.Representation.CuspidalInduction.PassageMap
/-! The compact isotypic space as the sum of images. This model
compares directly to the isotypic projector. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] {T X Y : S κ G}

def block (T X : S κ G) : Submodule κ X :=
  ⨆ f : T ⟶ X, (hom f).toLinearMap.range

theorem copy (f : T ⟶ X) (v : T) : hom f v ∈ block T X :=
  Submodule.mem_iSup_of_mem f ⟨v,rfl⟩

theorem least {W : Submodule κ X} (h : ∀ f : T ⟶ X, ∀ v, hom f v ∈ W) : block T X ≤ W := by
  apply iSup_le
  rintro f _ ⟨v,rfl⟩
  exact h f v

theorem map (f : X ⟶ Y) {v : X} (hv : v ∈ block T X) : hom f v ∈ block T Y := by
  have le : block T X ≤ (block T Y).comap (hom f).toLinearMap :=
    least fun g x => copy (g ≫ f) x
  exact le hv

theorem full (T X : S κ G) : Full X.representation (block T X) := by
  constructor
  · intro g x hx
    have le : block T X ≤ (block T X).comap (X.representation g) := by
      apply least
      intro f v
      change X.representation g (hom f v) ∈ block T X
      rw [← (hom f).isIntertwining _ _ g]
      exact copy f _
    exact le hx
  intro A h _ hv
  exact map (Components.arrow h) hv

theorem change {T' : S κ G} (e : T ≅ T') (X : S κ G) : block T X = block T' X := by
  have le {R S : Langlands.Parahoric.Coefficients.S κ G} (a : R ≅ S) : block R X ≤ block S X := by
    apply least
    intro f x
    have h := copy (a.inv ≫ f) (hom a.hom x)
    change hom (a.hom ≫ a.inv ≫ f) x ∈ block S X at h
    rwa [Iso.hom_inv_id_assoc] at h
  exact le_antisymm (le e) (le e.symm)

theorem nontrivial (h : T.IsIrreducible) : Nontrivial T := by
  unfold SmoothRep.IsIrreducible at h
  rw [_root_.Representation.irreducible_iff_isSimpleModule_asModule] at h
  exact IsSimpleModule.nontrivial (MonoidAlgebra κ G) T.representation.asModule

theorem iso_of_nonzero (h : T.IsIrreducible) (k : X.IsIrreducible)
    (f : T ⟶ X) (v : T) (nz : hom f v ≠ 0) : Nonempty (T ≅ X) := by
  have ne : hom f ≠ 0 := fun e => nz (by rw [e];rfl)
  have hi := (_root_.Representation.IsIrreducible.injective_or_eq_zero (hom f)).resolve_right ne
  have hs := (_root_.Representation.IsIrreducible.surjective_or_eq_zero (hom f)).resolve_right ne
  exact ⟨SmoothRep.mkIso ((hom f).ofBijective ⟨hi,hs⟩)⟩

variable [IsTopologicalGroup G] [CompactSpace G] (hG : InvertibleProOrder κ G)

theorem projector (hi : T.IsIrreducible) (X : S κ G) :
    (hom (typeProjector hG T hi X)).toLinearMap.range = block T X := by
  rw [typeProjector_range]
  refine le_antisymm (iSup_le fun f => ?_) (least fun f v => ?_)
  · rintro _ ⟨v,rfl⟩
    exact copy (ofHom f) v
  exact Submodule.mem_iSup_of_mem (hom f) ⟨v,rfl⟩

include hG in
theorem atom_iff (hi : T.IsIrreducible) (M : Subrepresentation X.representation)
    (hm : IsAtom M) :
    M.toSubmodule ≤ block T X ↔ Nonempty (T ≅ X.subrepresentation M) := by
  constructor
  · intro le
    obtain ⟨r,hr⟩ := extend_map hG (SmoothRep.subtype X M) (subtype_injective X M) (𝟙 _)
    have simple := Components.simple_piece X M hm
    by_contra hn
    have kill : block T X ≤ (hom r).toLinearMap.ker := by
      apply least
      intro f x
      exact LinearMap.mem_ker.mpr (by_contra fun nz =>
        hn (iso_of_nonzero hi simple (f ≫ r) x nz))
    let _ := nontrivial simple
    obtain ⟨v,hv⟩ := exists_ne (0 : X.subrepresentation M)
    exact hv ((hr v).symm.trans (kill (le v.property)))
  · rintro ⟨e⟩
    rw [change e]
    exact fun v hv => copy (SmoothRep.subtype X M) ⟨v,hv⟩

end CuspidalInduction.Blocks
