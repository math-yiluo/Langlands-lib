# Transport of a marking to a fixed tuple

Suppose a fixed tuple has a representative isomorphic at the source level to
a marked prime-local tuple with an away level. `MarkedTuple.recoveredIso`
precomposes the rational marking with the rationalization of that isomorphism.
The four transport formulas describe this operation before passage to a
regular fibre.

* If the underlying tuple isomorphism respects the arithmetic twist, the
  recovered marking intertwines both Frobenius and the algebra action.
  `twist_square` combines naturality of relative Frobenius with the square of
  twist isomorphisms in prime-local Hom. Rationalizing and composing with the
  marking gives Frobenius equivariance. For the action, use rational
  equivariance of the prime-to-\(p\) isomorphism and the marked action equation.
* Pullback of the prescribed polarization scales the fixed tuple polarization
  by the marking scalar times the rational image of the prime-to-\(p\) scalar.
  This follows by functoriality of rational pullback and rationalization of
  the isomorphism's polarization equation.
* The transported source orbit agrees with that of the marked tuple by
  functoriality of the Tate map and the orbit equation of the level isomorphism.
* Testing integrality of any Witt-fraction-field-valued function after pullback
  by the inverse marking gives equivalent conditions on the two integral
  Dieudonné modules. Indeed, the change of representative in the inverse
  marking induces a surjective integral linear equivalence, whose base change
  is exactly the extra pullback in the test.

These identities are internal consequences of the tuple and level isomorphism
laws and the functoriality of the three realizations used in the marking.
