# The translated top series in rational character coordinates

In the diagram of AGIKMS, Theorem 6.5.1, the top intertwiner lands in the Weyl translate of the sorted inducing series. To construct both integrals meeting there using rational flags, one must also express that translate by characters on the original Levi. This module gives the identification and an internal construction of the diagram from integrals written in these coordinates.

## Equality of the two series

Fix a parabolic root presentation and a lift represented by $g$ with Levi automorphism $i$. Suppose the indexed rational characters satisfy $i^*\delta'_j=\delta_j$. The series for $\delta'$ is formed on the transported inducing representation of the literal Weyl translate. `FlagCompact.translate_eq` identifies it with that translate, including its ordered norm list and its unramified twists.

For the norm list, write a target point as the image of a source point under the lift. `Valuations.pointLift_levi` then identifies the point in the Levi scheme with the image under $i$, so restriction of the character gives equality of the norms at each index. For the twists, `Valuations.pointLift_orders` identifies the integer valuation vectors. Substitution into `series_twist` gives the equality at every parameter.

## The two adjacent integrals

`Series.NormChart` records the list of norms and the unramified twists for a fixed series, leaving its rank, parabolic and inducing module unchanged. Extensionality first identifies the lists as homomorphisms and then the twists by evaluation. `IntegralData.targetChart` and `IntegralData.sourceChart` transport integral data along the resulting equality by substitution. Each operation preserves the lift and the action of the coefficient identification on vectors.

`IntegralDiagram.ofChart` uses the first operation on the sorted arrow and the second on the following reordering arrow. It preserves the given top lift and identity on vectors. The other four arrows pass through unchanged. The construction takes all six integrals as inputs and does not assert commutativity or regularity at the mark.
