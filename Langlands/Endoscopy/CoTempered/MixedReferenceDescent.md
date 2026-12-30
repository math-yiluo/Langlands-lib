# Reference normalization for a refined induction

`IsRefinementUnit.exists_bijective_referenceValue` gives the change of
normalization needed for the split middle block in `MixedPairInputs`.
It applies to any refinement for which each admissible coarse block is
isomorphic to the specified shifted induction. In particular, the
coarse blocks used for the integral may be reducible. Their reference
blocks enter only through the normalizing factors in `IsRefinementUnit`.

The argument adapts the pullback in `RefinedIntertwiningAtPointProof`
to the unit relation of `MixedMiddleFactors`. Write \(t\) for the affine
map on parameters. A bijective normalized value at \(t(s)\) comes with
a fine presentation regular there and an unnormalized presentation.
`exists_regular_refinedParameter_of_unnormalized` supplies a point on
the affine slice at which the latter is regular. Thus both presentations
admit `refinementPullback`. Call their pullbacks \(P\) and \(M\).
By `isUnnormalizedPresentation_refinementPullback`, \(M\) presents
the coarse integral with the same self-dual Haar measure.

Write \(N'/D'\) for the fine normalizer evaluated on the slice and
\(N/D\) for the reference normalizer. Applying the source and inverse
target equivalences to the cleared fine identity gives
\[
 (N' M_{\rm den}) P_{\rm num}=(P_{\rm den} D') M_{\rm num}.
\]
On a nonempty open set `IsRefinementUnit` gives \(aND'=bN'D\)
and \(N'\ne0\). Multiply the displayed equation by \(aN\) and
cancel \(N'\) to obtain
\[
 (N M_{\rm den})(a P_{\rm num})=(b P_{\rm den}D) M_{\rm num}.
\]
This is the reference identity for `P.scale a b`.
`RationalFamily.smul_num_eq_of_isOpen` extends it to all parameters
using analyticity of the scalar weights on the compact charts.

At \(s\), both \(a(s)\) and \(b(s)\) are nonzero. The new denominator
is therefore nonzero and the value is \(a(s)/b(s)\) times the fine
value transported through the two equivalences. All three maps and
the scalar multiplication are bijective. This argument makes no
assumption that \(s\) lies in the open comparison set.
