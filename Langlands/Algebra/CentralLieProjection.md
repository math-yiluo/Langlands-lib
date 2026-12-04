# Enveloping centres under Lie algebra maps that change only central directions

The image of a central Lie element commutes with the enveloping
generators, which generate the entire enveloping algebra. If a Lie
endomorphism \(p\) changes each \(X\) by a central Lie element
\(X-p(X)\), the image of an enveloping central element under the
lift of \(p\) commutes with the image of \(p(X)\) by multiplicativity.
It also commutes with the image of \(X-p(X)\) by centrality.
Adding these identities proves commutation with each generator.
`lift_lieProjection_mem_center` is this algebraic argument.
`liftLieProjectionCenter` restricts the lift to an algebra
endomorphism of the enveloping centre.
