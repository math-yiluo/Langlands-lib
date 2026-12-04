# Uniform fixed vectors for automorphic summands at a split place

`Langlands.Automorphic.DivisionHeckeClass.divisionMemberGammaSplitLevel` proves
`DivisionMemberGammaSplitLevelStatement` by applying
`divisionMemberGammaSplitLevel_of_local` to `splitSimpleAlgebraGammaLevel`.

The local theorem gives the lower bound \(c=(r+1)a(\psi)\), where \(a(\psi)\)
is `additiveConductor` for the completion. For an upper bound \(N\) it gives
fixed vectors at principal congruence level \(\max(1,(N-c).{\rm toNat})\).
The argument uses the Godement–Jacquet matrix functional equation, the
character shift of Deligne–Kazhdan–Vignéras, B.1.e, and the conductor
bounds for the inducing blocks. The rank-one input is Tate's local
conductor theorem, as recalled in Jacquet–Piatetski-Shapiro–Shalika (1981),
§1.1. The higher-rank input is the supercuspidal case of §5.1. The fixed
vectors of the inducing blocks give a fixed vector in the original
representation by Casselman's Jacquet-module argument.
[Local proof](SplitSimpleAlgebraGammaLevel.md)

The reduction takes a nonzero bi-smooth coefficient of an irreducible
admissible representation occurring at the place. The member gamma
factor satisfies the local functional equation on that singleton
coefficient. The local lower bound therefore applies to the member
gamma factor. The pullback of the common local subgroup through the
unit chart is open, and the equivariant injection sends a nonzero local
fixed vector to a nonzero fixed vector in the automorphic summand.
[Reduction proof](DivisionMemberGammaSplitLevelReduction.md)
