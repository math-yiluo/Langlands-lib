import Langlands.Ngo.Hitchin.SmoothCameralNonemptyStatement
import Langlands.Ngo.Hitchin.CameralChartEvaluation
import Langlands.Ngo.Hitchin.GenericRegularParameter
import Langlands.Ngo.ToralTwistCoverProof

/-! # Nonemptiness of the smooth generically regular cameral locus -/

universe u v w z
open AlgebraicGeometry
namespace Langlands.Ngo.Hitchin

/-- The finite twisted cameral cover admits a generically regular parameter
whose cameral curve is smooth. -/
theorem smoothCameralNonempty : SmoothCameralNonemptyStatement.{u,v,w,z} := by
  intro k _ _ X _ _ _ D hD M _ _ _ I _ N _ _ _ P _ b h Θ _ _ ρ act A δ E hC B _ e
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsFinite A.cover.left := (toralTwistCover k P b h X.hom ρ act A).1
  have : IsFinite (E.twistedCover D).left := twistedMap_finite E.cover_equivariant D
  have : Smooth (toralBase k P).hom := Wall.smooth_base b h
  obtain ⟨t, hB, ht, hreg⟩ := exists_generic_regular_parameter X E D b h hD hC B e
  exact ⟨inferInstance, t, hreg, Wall.generic_smooth X b h E D hD hC B e t ht⟩

end Langlands.Ngo.Hitchin
