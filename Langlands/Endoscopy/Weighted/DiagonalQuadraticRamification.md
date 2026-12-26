# Quadratic ramification at a simple endoscopic zero

Let $U$ be a finite lift of the diagonal model. Write $A$ for the first
cover chart, $E$ for its fraction field and $T$ for the field of the lift.
Assume that the order of the ambient Weyl group is invertible in the
constant field. Let $q$ be a maximal ideal of the normalization of $A$ in
$T$ and suppose the endoscopic discriminant of the tuple has a simple zero
at $q\cap A$.

`FiniteLift.ramification_eq_two` proves $e(q/(q\cap A))=2$.
`baseRamification_eq_two` gives the same index over the first quotient
chart, by the tower law and the unramified deck quotient.
`inertia_card_eq_two` gives order two for the inertia group in
$\operatorname{Gal}(T/E)$ by `ramification_eq_card`.

## Proof

Choose a basis of the character lattice. The tuple `integralCoordinates`
is the evaluation of the integral lift on this basis. Evaluating an invariant
in these coordinates gives the generic point of the tuple of sections,
by checking the coordinate map on variables and using the generic lift's
image identity. In particular the generator polynomials take the prescribed
values in $A$.

If an element of $\operatorname{Gal}(T/E)$ fixes every coordinate, its Weyl
action fixes the toral vector by linearity. Regularity and the Weyl order
hypothesis imply that this action is trivial. Faithfulness over $E$ then
makes the Galois element trivial. This proves `polynomial_fibre`.

The endoscopic Weyl order divides the ambient one. Thus
`tameJacobianBound_of_unit` applies to the endoscopic generators. The square
of the Jacobian divides the endoscopic root product, which evaluates to the
image of the given discriminant. `IntegralPolynomialFibre.ramification_le_two`
now bounds the index by two. The pairing of opposite roots in
`even_ramification_of_simple` gives evenness, and the index is positive
because it is the order of a finite inertia group.
