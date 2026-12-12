# Central scalars under the inverse Cayley transform

The inverse Cayley transform for a real root is the quarter-turn
adjoint exponential of its root triple. `inverseCayleyComplexEquiv`
restricts it to the complexifications of the two real Cartans. It
fixes the real root kernel and sends the coroot to \(-i\) times the
compact direction \(E-F\).

The adjoint exponential lifts to the enveloping algebra and acts as
the identity on its center. The proof compares the matrix of the
adjoint exponential with the enveloping lift in `AdjointExponential`.
The uniqueness of the Lie map with that matrix identifies the
enveloping actions.

`shiftedVermaCentralCharacter_inverseCayley` uses the transport of
shifted Verma scalars in `CartanVermaTransport`. Pulling the parameter
back from the inverse Cayley Cartan gives the same scalar on an
ambient central element. The two positive systems may be chosen
independently. The restriction to the root kernel and the image of
the coroot give the parameter comparisons in the shared directions
and in the direction transverse to the wall.

The Cartan map uses the \(SL_2\) inverse Cayley calculation of
Knapp–Zuckerman, *Classification of irreducible tempered
representations of semisimple groups I* (1982), §4. The central scalar
comparison follows from the complex Lie equivalence and the
half-sum shift.
