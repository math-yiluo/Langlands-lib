import Langlands.Ngo.RegularOrbit
import Langlands.Ngo.RootDiscriminantNonzero
import Langlands.GroupScheme.SchematicGroupIdentities

/-! # Schematic density for a smooth orbit map -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

theorem sectionOrbit_quasiCompact_of_affine {S : Scheme.{u}} {H : GroupScheme S} {Z C : Over S}
    [IsAffineHom H.X.hom] [IsAffineHom C.hom] [IsSeparated Z.hom]
    (q : H.X ⊗ C ⟶ Z) : QuasiCompact q.left := by
  have : QuasiCompact (q.left ≫ Z.hom) := by
    rw [q.w]
    change QuasiCompact (pullback.fst H.X.hom C.hom ≫ H.X.hom)
    infer_instance
  exact QuasiCompact.of_comp q.left Z.hom

theorem sectionOrbit_dominant_of_integral {S : Scheme.{u}} {H : GroupScheme S} {Z C : Over S}
    [IsIntegral Z.left] (b : SchemeAction H Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    [QuasiCompact (sectionOrbit b ε).left] (hs : Smooth (sectionOrbit b ε).left) :
    IsSchemeTheoreticallyDominant (sectionOrbit b ε).left := by
  let a : Z ⟶ H.X ⊗ C := CartesianMonoidalCategory.lift 1 χ
  have : Nonempty (H.X ⊗ C).left := Nonempty.map a.left inferInstance
  rw [isSchemeTheoreticallyDominant_iff_isDominant]
  exact ⟨(sectionOrbit b ε).left.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩

/-- For the Lie algebra, the orbit of a section is schematically dense
as soon as the orbit map is smooth. -/
theorem lieSectionOrbit_properties {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
    (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
    (hs : Smooth (sectionOrbit b ε).left) :
    QuasiCompact (sectionOrbit b ε).left ∧ IsSchemeTheoreticallyDominant (sectionOrbit b ε).left := by
  have : IsDomain (Lie.functionAlgebra G) := symmetricAlgebra_domain_over_field k _
  have : IsIntegral (Lie.vectorScheme G).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (Lie.functionAlgebra G))))
  have : IsSeparated (Lie.vectorScheme G).hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k (Lie.functionAlgebra G))))
    infer_instance
  have : IsAffineHom (toralBase k p.rootDatum).hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (toralInvariants k p.rootDatum))))
    infer_instance
  have hqc := sectionOrbit_quasiCompact_of_affine (H := G) (sectionOrbit b ε)
  exact ⟨hqc, sectionOrbit_dominant_of_integral b χ ε hs⟩

end Langlands.Ngo
