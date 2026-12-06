# Algebraic coinduction from a Levi quotient

`parabolicCoinduction` is a space of complex linear maps from the
enveloping algebra of the ambient Lie algebra to the space of a Levi
representation. Left multiplication in the argument by a Levi
generator acts on the value through the given representation. Left
multiplication by a generator of the positive subalgebra gives zero.

Precomposition by right multiplication preserves both conditions and
defines `parabolicCoinductionAction`. The resulting Lie action is
`parabolicCoinductionLie`.

Given a Levi-equivariant linear map \(q\) that kills all positive
images, `toParabolicCoinduction` sends \(v\) to the map
\(u \mapsto q(uv)\). Multiplicativity of the enveloping action proves
its intertwining property. Evaluation at the identity of the
enveloping algebra recovers \(q\), so for a simple original
representation the extension of a nonzero \(q\) is injective.
