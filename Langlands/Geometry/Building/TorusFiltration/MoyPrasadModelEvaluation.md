# Evaluating the integer-depth map in a fractional-depth model

`minimalCongruentMoyPrasadHom_of_model` computes the integer-shift
comparison by using any smooth model whose integral points map into those
of the chosen fractional-depth model. The source point and tangent are
specified in the appropriate positive-level congruence subgroup and Lie
lattice. The proof extends the generic identity to a model homomorphism
using Kaletha–Prasad Corollary 2.10.10. Functoriality of the congruence–Lie
map then identifies the class of the actual tangent representative in the
chosen model. Projection to the desired depth quotient gives the formula.

`IntegralModel.exists_smul_lieMap_of_mem_lieLatticeAt` expresses an element
of a positive Lie-lattice power as the product of a principal generator
of the maximal-ideal power and the generic image of an integral tangent.
This follows from the definition of `lieLatticeAt` and the principal ideal
formula for a scalar multiple of a submodule.

The model computation implements the functoriality used in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Proposition A.5.19(3) and
Proposition B.10.16, printed pp. 642 and 694–695.
