import Langlands.Global.AdelicBlockLeviNormOneProduct
import Langlands.Global.AdelicBlockLeviSliceCuspidality

/-! # Coordinates of a block inclusion in a standard Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearStandardFamily

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear AdelicGroupPoints
  GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "𝕜" => CommRingCat.of F
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n B)
local notation "Gᵢ" i => groupScheme (Fin (B.size i)) 𝕜

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) 𝕜).X.left :=
  isAffine_groupScheme (Fin d) _

private local instance (d : ℕ) : LocallyOfFiniteType (groupScheme (Fin d) 𝕜).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin d)).smooth
  inferInstance

/-- In the adelic block coordinates, the inclusion has identity in the other blocks. -/
def AdelicBlockLeviInclusionCoordinatesStatement : Prop :=
  ∀ (i : Fin B.length) (x : AdelicGroupPoints F (Gᵢ i)),
    blockLeviAdelicEquiv F B (map F (Gᵢ i) M (blockLeviBlockInclusion F B i) x) =
      Pi.mulSingle i (adelicHomeomorph F (B.size i) x)

theorem blockLeviAdelicEquiv_blockLeviBlockInclusion :
    AdelicBlockLeviInclusionCoordinatesStatement F B := by
  intro i x
  funext j
  change leviPointsHom B (map F (Gᵢ i) M (blockLeviBlockInclusion F B i) x) j = _
  rw [← matrixLeviPoint_leviIso, ← map_comp_apply_of_hom, blockLeviBlockInclusion,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← affinePointsEquiv_blockProjectionHom]
  change affinePointsEquiv (Fin (B.size j)) 𝕜 _
    ((x ≫ (blockInclusionHom B 𝕜 i).hom.hom) ≫ (blockProjectionHom B 𝕜 j).hom.hom) = _
  by_cases hji : j = i
  · subst j
    have hcomp : blockInclusionHom B 𝕜 i ≫ blockProjectionHom B 𝕜 i = 𝟙 (Gᵢ i) := by
      apply hom_ext_points
      intro T z
      apply (pointsEquiv (Fin (B.size i)) 𝕜 T).injective
      simp only [Grp.comp_hom_hom, ← Category.assoc, Grp.id_hom_hom, Category.comp_id,
        pointsEquiv_blockProjectionHom, blockLeviPointsEquiv_blockInclusionHom,
        Pi.mulSingle_eq_same]
    rw [Category.assoc, ← Grp.comp_hom_hom, hcomp, Grp.id_hom_hom, Category.comp_id,
      Pi.mulSingle_eq_same]
    rfl
  · have hcomp : (x ≫ (blockInclusionHom B 𝕜 i).hom.hom) ≫
        (blockProjectionHom B 𝕜 j).hom.hom = 1 := by
      apply (pointsEquiv (Fin (B.size j)) 𝕜 _).injective
      simp only [pointsEquiv_blockProjectionHom, blockLeviPointsEquiv_blockInclusionHom,
        Pi.mulSingle_eq_of_ne hji, map_one]
    rw [hcomp, map_one, Pi.mulSingle_eq_of_ne hji]

/-- In norm-one coordinates the inclusion is the inclusion of a single factor. -/
theorem blockLeviNormOneEquiv_blockLeviBlockInclusion (i : Fin B.length)
    (x : normOneSubgroup F (Gᵢ i)) :
    blockLeviNormOneEquiv F B (mapNormOne F (Gᵢ i) M (blockLeviBlockInclusion F B i) x) =
      Pi.mulSingle i x := by
  funext j
  apply Subtype.ext
  apply (adelicHomeomorph F (B.size j)).injective
  rw [adelicHomeomorph_blockLeviNormOneEquiv, mapNormOne_val,
    blockLeviAdelicEquiv_blockLeviBlockInclusion F B i x.val]
  by_cases hji : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne hji, Subgroup.coe_one, map_one]

end Langlands.Global.GeneralLinearStandardFamily
