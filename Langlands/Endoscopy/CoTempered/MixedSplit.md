# The endoscopic split at the marked summand

`MixedSplitStatement` combines the same-type comparison of AGIKMS,
Lemma 7.6.2 (pp. 135–137), with the identification of the mixed head
in Lemma 7.6.1. It uses the restricted comparison of Corollary 4.5.3
through `MixedSignStatement`.

`P` is the smaller induction at the unhatted key `x`, `Q` is its dual
at `y`, and `h` is the inner tempered induction at `b`. Fix a summand
`j` of `P` whose inducing label corresponds to the residual head at
`i₀`. The comparison `T` takes hatted labels back to unhatted labels.
It inverts the ambient Aubert map at the selected label and transports
`s` to the component of the simultaneous flip on `P`.

`MixedSplit.Family` specifies the hatted Arthur family in common Weil
coordinates. It has uniform parity and is tempered away from the
specified index of `A₀`. The last index is a separate occurrence of
`G`, even when the GL block is repeated. Equal dimensions and heterogeneous
equalities identify both entries with the arguments of the cross ratio.
`MixedSplit.Normalizations` requires the twisted operator comparisons
on the whole family and the plus family with the same additive character
and Haar measure. It also requires the tempered sign formula on the
minus factor. The weight strings for the diagonal are supplied separately.

The conclusion gives the action on `P` and a summand above `i₀` whose
head is the ambient dual of the marked label. The rank correction times
`MixedCross.ratio` extends at zero to the unhatted sign divided by the
sign of this inner summand evaluated after erasing the mixed block.
The single-occurrence comparison applies because `MixedActionStatement`
gives multiplicity one for the dual head. `MixedRankStatement` expresses
the quotient of rank signs on the same family. This implication assumes
the representation and transfer data, including the normalized operators.
