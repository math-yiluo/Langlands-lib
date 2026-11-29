# The Lie algebra of a maximal torus over the complex field

`targetMapComplexLieHom` is the Lie differential over a field \(k\) with
a complex algebra structure, viewed as a complex-linear map. Restriction of
scalars preserves its carrier map, the image of the torus differential, and
the Lie bracket. A complex weight equation is the same adjoint equation over
\(k\) after applying the complex algebra map to the weight function.

`isSplitCartan_complexTorusRange` applies this comparison to a maximal torus
of a connected reductive group over an algebraically closed field \(k\) of
characteristic zero, where the complex algebra map is surjective. The torus
is split. Its algebraic weight spaces span the tangent Lie kernel and each
corresponds to a complex weight by the coefficient field isomorphism. The
zero weight is the torus differential range, which is therefore abelian.

A nonzero complex weight with nonzero weight space lifts to the differential
of an algebraic root. The algebraic root line over \(k\) becomes a complex
line by composing its linear equivalence with the coefficient field
isomorphism. The normalized opposite root vectors and their bracket in the
torus range give the triple for this weight. Proportional complex roots lift
to proportional algebraic root differentials, whose proportionality
factor is \(1\) or \(-1\).
