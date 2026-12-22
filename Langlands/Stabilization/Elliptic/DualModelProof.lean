import Langlands.Stabilization.Elliptic.DualModel.Compare

/-! # Existence of a matrix L-group with coherent dual torus embeddings -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Endoscopy Langlands.Endoscopy.Generic
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic

/-- The dual model attached to a chosen maximal torus over the number field. -/
def dualModelOfChoice {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (a₀ : Choice F G) :
    DualModel F G (theLGroup hG a₀) := by
  have hs : ∃ H : Subgroup Gal(AlgebraicClosure F/F), IsOpen (H : Set Gal(AlgebraicClosure F/F)) ∧
      H ≤ (outerProj hG a₀).ker := by
    obtain ⟨H, hH, -, hle⟩ := exists_open_le_ker_star hG a₀
    refine ⟨H, hH, ?_⟩
    rw [MonoidHom.ker_rangeRestrict]
    exact hle
  exact
    { closed := lgroup_closed _ _ _ hs
      section_exists := lgroup_section _ _ _ hs
      algebraic := lgroup_algebraic _ _ _
      reductive := lgroup_reductive _ _ _
      embed := embed hG a₀
      isDual := fun a =>
        ⟨embed_injective hG a₀ a, embed_range_le hG a₀ a, embed_diagonal hG a₀ a,
          embed_centralizer hG a₀ a,
          ⟨(pin hG a).isConnectedReductive, (pin hG a).rootIndex, (pin hG a).finiteRootIndex,
            (pin hG a).rootDatum, (pin hG a).isRootDatum, (pin hG a).isReduced,
            embed_coroots hG a₀ a⟩,
          embed_galois hG a₀ a⟩
      compare := fun a b e => embed_compare hG a₀ a b e }

/-- Every connected reductive group over a number field has a matrix L-group with a
coherent system of dual torus embeddings. -/
theorem dualModelStatement : DualModelStatement := by
  intro F _ _ G hG
  have := hG.isAffineHom
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  exact ⟨theLGroup hG (chosenChoice F G hG), ⟨dualModelOfChoice hG (chosenChoice F G hG)⟩⟩

end Langlands.Stabilization.Elliptic
