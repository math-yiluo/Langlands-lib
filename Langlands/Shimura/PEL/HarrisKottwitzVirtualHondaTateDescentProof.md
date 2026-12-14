# Restriction to a basis of fixed vectors

`virtualCyclicDescent` proves `VirtualCyclicDescentStatement`. Choose a primitive element of the finite separable extension. Its first $r$ conjugates under the cyclic generator are distinct, since two automorphisms agreeing on the generator of the field are equal. Their differences are therefore units. Apply `Langlands.span_cyclicSemilinear_fixed_eq_top` and extract a basis of $V$ from the fixed vectors.

In this basis $D$ acts by $\sigma$ on coordinates. Thus the fixed vectors are exactly the $L$-span of the chosen basis. Restricting scalars on this basis proves the dimension assertion. Commutation allows the action to restrict to the fixed space, and equality of two restricted operators implies equality on the whole basis. Faithfulness follows from that of the initial action.
