# Descent from a quotient torus using a dual matrix model

For the refinement in Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.2, the ordinary image of the chosen point of the dual quotient torus must belong to the Galois-fixed center. This module gives a criterion for that step using the matrix realization and a chosen maximal torus over a characteristic-zero field with algebraic closure. It works with a valid finite central quotient and does not require a pinning.

`ordinaryPoint` restricts the given character along the cocharacter map of the quotient and embeds the result in the dual group. Suppose it commutes with the whole dual group. Suppose also that over each element of a dense group image in the absolute Galois group some lift in the matrix L-group fixes this point by conjugation. Then `existsUnique_model` gives a unique plus character with the prescribed `modelCoordinates`.

* `trivial_coroot` conjugates each dual root homomorphism by the restricted point. Injectivity at the parameter 1 forces the character to kill the root. The integral span is the image of the cocharacters of the simply connected covering torus.
* `fixed_of_lifts` compares a fixing lift with the lift implementing the Galois action on the torus. Their ratio belongs to the dual group. The cocharacter action factors through a finite extension, so density gives invariance for the full Galois group.
* Passing to the coroot quotient and changing presentation gives a fixed character of the algebraic fundamental group. `existsUnique_plus` descends the supplied quotient torus character. Surjectivity of the projection onto the plus lattice gives uniqueness.
