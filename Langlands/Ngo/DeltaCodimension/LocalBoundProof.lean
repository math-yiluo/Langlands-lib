import Langlands.Ngo.DeltaCodimension.SplitDefect
import Langlands.Ngo.DeltaCodimension.UniformStrataProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # Coheight of a jet of positive split defect -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

universe u v w x y

/-- A jet of positive split defect `i` has coheight at least `i + 1` at the uniform level. -/
theorem localBound : LocalBoundStatement.{u, v, w, x, y} := by
  intro K Ω _ _ _ _ φ ι _ X Y _ _ _ _ _ _ P _ b hK F a d i ha hi hid
  let := Fintype.ofFinite ι
  have := finite_weylGroup P
  obtain ⟨ξ, _, _, hstrata⟩ := uniformStrata.{v, x, y, u, w} K ι X Y P b hK F d
  obtain ⟨hbound, hdetect⟩ := hstrata i hid
  obtain ⟨p, hp, hmem⟩ := (hdetect Ω φ a).mp ha
  refine ((hbound p hp).2 hi).trans ?_
  unfold Langlands.AlgebraicGeometry.schemeCodim
  exact iInf₂_le _ hmem

end Langlands.Ngo.DeltaCodimension
