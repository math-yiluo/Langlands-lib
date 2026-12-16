# Varying one factor of a restricted tensor

The local insertion identities of `KPSectionCornerTrace` require a finite sum
of evaluations of the varying test, valid for simultaneous left and right
translation. This module verifies that condition for the ordinary and covered
restricted tensors used in trace comparison.

`IsSectionExtension.of_product` lifts a point through the surjection from a
restricted product. For a test changed at $i$, the factors off $i$ have finite
multiplicative support because almost all are one on their defining subgroups.
Their product is unchanged by either translation at $i$. It therefore multiplies
each coefficient in the local evaluation formula. In the linear case the local
map is the identity and a single evaluation suffices.

For a cover, `sectionCoverUpdate` replaces the factor at $i$ by the
anti-genuine projection of the test. This allows arbitrary Schwartz–Bruhat
inputs, including normalized subgroup indicators. The projection averages
over the coefficient group $A$ with weights $\varepsilon(a)/|A|$. Centrality
moves the translating element inside both local translations, giving the
required finite sum. The updated factors still transform by
$\varepsilon^{-1}$ and retain the almost-everywhere condition, so the
restricted tensor pulls back to their product under the cover map.
`IsSectionExtension.coverTensor` applies the product argument to this map.

`IsSectionExtension.pullback` also transports the evaluation formula along
a topological group isomorphism by applying its inverse to each evaluation
point.
