# Action on a rational face

`rationalFaceActionOfLevi` specializes `FaceAction.ofTits` to the rational
comparison used to extend the connected Aubert isomorphism of AGIKMS,
Theorem B.2.3(5). Given twists of the two rational families it suffices to
check `LeviCompatibility` at the coarse opposite parabolic in the standard
Levi chart. This includes the rank-zero case.

The relative Tits system has base the rational points of the minimal
standard parabolic. Standard parabolic monotonicity gives inclusion of the
base in every parabolic indexed by removed roots. To verify injectivity,
`rationalFaceFamily_injective` applies the order reflection lemma
`TwistedParabolic.subset_of_standardParabolicPoints_le` in both directions.
This recovers equality of sets of simple characters. Injectivity of `rootSet`
and cancellation of complements then recover the removed roots. These two
facts give the hypotheses of the rigidity argument for any lift of the
specified longest representative.
