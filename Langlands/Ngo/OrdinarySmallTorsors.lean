import Langlands.Ngo.OrdinaryTransverse

/-! # Full Picard torsors at discriminant order zero or one -/

set_option autoImplicit false
namespace Langlands.Ngo
universe u i y

/-- On each side of the ordinary pair separately, a small full discriminant
order implies simple transitivity on the completed geometric Lie cosets. -/
def OrdinarySmallTorsorsStatement : Prop :=
  ∀ P : OrdinaryPair.{u,i,y}, P.SmallEndoscopicTorsor ∧ P.SmallAmbientTorsor

end Langlands.Ngo
