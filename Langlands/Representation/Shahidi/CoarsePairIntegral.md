# The coarse exchange in the literal pair model

`twoBlockProductSmoothRep` bundles the ordered normalized product of two
smooth factors. The coarse source of the exchange \(A(BC)\to(BC)A\) uses
the singleton and the inner pair as stage representations at outer parameter
zero. The literal source puts the singleton exponent in its first outer
coordinate and uses the normalized product of the two twisted trailing
representations as its second inducing factor.

`firstPastPairCoarsePairFactors` removes the zero outer twists of the stage
representations, applies the induction-in-stages factor equivalences, and
identifies each factor with the corresponding twisted factor in the literal
source. Inducing these maps in the source order and the permuted target order
gives `firstPastPairCoarsePairSource` and `firstPastPairCoarsePairTarget`.
`firstPastPairCoarsePairIntegral` applies naturality for maps of twisted
inducing factors. It says that the two identifications commute with
convergent integrals taken with the same additive Haar measure.
