import Langlands.Ngo.ToralCoverFreeProof

/-! # Flatness and surjectivity of the toral quotient -/

set_option autoImplicit false

universe u v z
namespace Langlands.Ngo
open AlgebraicGeometry

theorem toralCoverFlat_of (free : ToralCoverFreeStatement.{u,v,u,z}) :
    ToralCoverFlatStatement.{u,v,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b h
  obtain ⟨basis⟩ := free k ι X Y P b h
  let := Module.Free.of_basis basis
  exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
    (algebraMap (toralInvariants k P) (toralAlgebra k X)))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)

/-- The split toral quotient is flat and surjective in good characteristic. -/
theorem toralCoverFlat : ToralCoverFlatStatement.{u,v,z} :=
  toralCoverFlat_of toralCoverFree

end Langlands.Ngo
