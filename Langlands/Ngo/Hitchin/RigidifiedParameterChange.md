# Changing the parameter scheme of a rigidified Picard representation

Fix a curve family \(X/B\), a parameter scheme \(A/B\), a coefficient
space \(C/X\) and a commutative group scheme \(J/C\). A parameter
\(a:A\times_B X\to C\) and a mark \(x:A\to X\) determine a Picard
functor of framed torsors. Suppose `RigidifiedRepresentation` supplies
a smooth representing group \(E/A\), thinness of the groupoids and
compatibility of multiplication with the contracted product.

`RigidifiedParameterChangeStatement` asserts that for every
\(T\to A\) the restricted parameter `testParameter X a T` and the
mark obtained by composing with \(x\) admit a rigidified representation
whose group is the pullback of \(E\) to \(T\). No condition on the
map \(T\to A\) is required. The curve \(X/B\) and coefficients \(J/C\)
remain fixed.

This is a consequence of the definition of `RigidifiedRepresentation`
and the pullback adjunction on points. A test over \(T\) also tests
the original functor by composition. In particular, the geometric
fibres of a framed group family can be used as the framed models
in the comparison of Picard ranks.
