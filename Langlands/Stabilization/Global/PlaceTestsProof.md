# Proof of the slice criterion

`placeTests` proves [PlaceTestsStatement](PlaceTests.md) for the products in Arthur (3.5.12) and Mok (4.3.31). The projection at $v$ sends $j_v(x)y$ to $x$ since $y_v=1$, and removing that coordinate gives $y$. Thus `HeckeData.multiplyAt_apply` computes the product with no normalization constant.

The forward closure implication uses inclusion of generators in each span. For the converse `slices` applies span induction first in the local variable and then in the complementary variable. Distributivity and scalar linearity of multiplication preserve membership in the symmetric submodule. Finally, if $g(y)\ne 0$, restricting a global product at $y$ gives the slice $g(y)f$, which can be scaled by $g(y)^{-1}$. Restriction at an $x$ with $f(x)\ne 0$ recovers $g$ by the same argument.
