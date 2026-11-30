import Langlands.Representation.CuspidalSupport.RationalBlockCenterReduction
import Langlands.Representation.CuspidalSupport.RationalSummandHomEquivalenceProof

/-! # Renard VI.4.5: the center of the inertia block is the center of `End Π`

For an irreducible cuspidal `π` and an irreducible smooth `ρ` of the common norm
kernel with an injective equivariant map into the restriction of `π`, the compact
induction `Π` of `ρ` lies in the inertia block `M(G)[π]`, and evaluation at `Π`,
`z ↦ z_Π`, is a ring isomorphism from the center of the block onto the center of
`End Π`. The conditional reduction `rationalSummandBlockCenter_of_homEquivalence`
is applied to the proof `rationalSummandHomEquivalence` of the VI.4.1 Theorem. -/

namespace Langlands.CuspidalSupport

universe uF uV

/-- **Renard VI.4.5**, the isomorphism `Z[π] ≃ Z`: the compact induction `Π` of an
irreducible summand `ρ` of the restriction of an irreducible cuspidal `π` to the
common norm kernel lies in the inertia block, and the component at `Π` is a ring
isomorphism from the center of the block onto the center of `End Π`. -/
theorem rationalSummandBlockCenter : RationalSummandBlockCenterStatement.{uF, uV} :=
  rationalSummandBlockCenter_of_homEquivalence rationalSummandHomEquivalence.{uF, uV}

end Langlands.CuspidalSupport
