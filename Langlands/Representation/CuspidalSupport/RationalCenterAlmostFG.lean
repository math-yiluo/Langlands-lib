import Langlands.Group.Center.CommGroup
import Langlands.Representation.Aubert.General.RationalPointFamily
import Langlands.Representation.Plancherel.RationalImageLattice
import Langlands.Representation.Plancherel.RationalNormKernelCentralCover
import Langlands.Representation.Plancherel.RationalNormKernelTopology

/-! # Almost finite generation of the center of a reductive group of local points -/

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.CuspidalSupport.GeneralCoefficients

open GroupScheme Aubert.General.RationalPointFamily Plancherel

universe u

/-- The full center of the group of rational points of a connected reductive group
has a compact open subgroup with finitely generated quotient. -/
theorem rationalCenterAlmostFG (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := pointTopology
    let Z := Subgroup.center (rationalPoints G)
    ∃ K : OpenSubgroup Z, IsCompact (K : Set Z) ∧ ∃ _ : K.toSubgroup.Normal,
      Group.FG (Z ⧸ K.toSubgroup) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := pointTopology
  let Z := Subgroup.center (rationalPoints G)
  let v := (rationalValuationImageProjection G).comp Z.subtype
  have hv (z : Z) : z ∈ v.ker ↔ z.val ∈ rationalCommonNormKernel G := by
    rw [← rationalValuationImageProjection_ker G]
    rfl
  have ho : IsOpen (v.ker : Set Z) := by
    have he : (v.ker : Set Z) =
        Subtype.val ⁻¹' (rationalCommonNormKernel G : Set (rationalPoints G)) := Set.ext hv
    rw [he]
    exact (isOpen_rationalCommonNormKernel G).preimage continuous_subtype_val
  refine ⟨⟨v.ker, ho⟩, ?_, show v.ker.Normal from inferInstance, ?_⟩
  · change IsCompact (v.ker : Set Z)
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have he : Subtype.val '' (v.ker : Set Z) =
        ((rationalCommonNormKernel G ⊓ Z : Subgroup (rationalPoints G)) : Set (rationalPoints G)) := by
      ext g
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(hv z).mp hz, z.property⟩
      · rintro ⟨hg, hz⟩
        exact ⟨⟨g, hz⟩, (hv _).mpr hg, rfl⟩
    have hc : IsCompact ((rationalCommonNormKernel G ⊓ Z : Subgroup (rationalPoints G)) :
        Set (rationalPoints G)) :=
      isCompact_rationalCommonNormKernel_inf_center G hG
    rw [← he] at hc
    exact hc
  · change Group.FG (Z ⧸ v.ker)
    let : CommGroup Z := Langlands.Group.Center.centerCommGroup (rationalPoints G)
    have : Module.Finite ℤ (Additive (rationalDiscreteValuationImage G)) :=
      (rationalReductiveImage_free_finite G hG).2
    exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp
      (Module.Finite.of_injective (MonoidHom.toAdditive (QuotientGroup.kerLift v)).toIntLinearMap
        (QuotientGroup.kerLift_injective v)))

end Langlands.CuspidalSupport.GeneralCoefficients
