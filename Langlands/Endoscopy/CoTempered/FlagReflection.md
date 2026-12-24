# Coordinates of a reflected flag

For the two columns in AGIKMS, Theorem 6.5.1, Steps 1 and 2, the reflected inducing representation lives on the original Levi. The character for a given parameter coordinate is pulled back by the inverse Levi automorphism. This module constructs coordinates on that translated representation and checks the parabolic comparison used to form a standard integral.

`Coordinates.Reverses` specifies the action on the split component of an existing representative. It requires compatibility with the Levi lift, the signed reversal of the positive block axes, and equality of the degrees at opposite positions of the moving string. `powers` pairs the translated characters with these new axes. Associativity of composition and restriction of rational characters cancel the inverse automorphism.

The relabeled matrix coordinates use the same diagonal torus map. The new axes give the required coefficient table by `Reversal.coefficient`. Reversing both axes and labels leaves each signed dilation unchanged. The degrees are unchanged by hypothesis, so the original maximal split basis supplies all the required duality data in `Reverses.coordinates`. Reversing the coefficients together with the axes also preserves the cocharacter defining the flag.

`matches_reversal` proves the comparison for a pair of orders with the prescribed coefficient transport. `matches_of_axes` and `matches_vertical` prove the comparisons in the two columns using the action on the original axes. This uses only the compatibility of each supplied lift on the split component and the indicated action on axes. The existence of such lifts and the normalization of the integrals are separate inputs.
