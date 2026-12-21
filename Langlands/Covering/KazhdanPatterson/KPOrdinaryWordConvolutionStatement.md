# Ordinary convolution for an outside word

`KPOrdinaryWordConvolutionStatement` formulates the ordinary operator identity
for the regular cutoff comparison. Work over a number field with compact
additive adele quotient. Take a smooth compact archimedean kernel $g$ on
ordinary $\mathrm{GL}_2$ and a Schwartz–Bruhat function at each place in a
finite set $V$. Transport these functions by the canonical completion charts
`kpTraceCompletion`. Extend the matrix tests by integral subgroup indicators
away from $V$.

The first identity says that the resulting restricted test on the group
scheme points is the pullback of the joint matrix test. Its archimedean
function is $g$ expressed through `jointCoordinates`, with no factorization
assumption. For any outside word $l$, update the finite factors by
`kpJointWordLinear` applied to `tameLetters l`. The test so obtained on the
group scheme points is continuous and compactly supported. Its integral
against the canonical bounded right action with full Haar measure, multiplied
by `jointMomentScale V l`, equals the ordinary word operator applied to the
original restricted action on every vector.

This internal statement puts the ordinary operator in the same word
normalization as the covering operator. It does not assert a trace identity.
