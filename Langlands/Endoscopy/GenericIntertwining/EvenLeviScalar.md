# Standard parameters and central scalars of even orthogonal Levis

`EvenLeviScalarStatement` gives the parameter and representation inputs to the scalar comparison for AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. It treats the p-adic special and full even orthogonal groups, in the ordinary block and the wing models. The archimedean case is separate.

Fix a splitting coordinate over an extension of the ground field, and a full general linear correspondence. Each clause assumes the indicated tempered Levi parameter for the Artin normalization of that correspondence. The full cases use `Even.fullParabolic` with the given parabolic decomposition. The general linear factors act through the actual inducing model.

`EvenBlocks.ScalarParameter` spells out the common conclusion. Given a realization over the bottom field, a path with the prescribed initial positive weights, continuous Weil–Deligne block pairs, the arithmetic constants, a square root in the algebraic closure and a splitting for the discriminant, there is a `PadicClassical.Parameter` with those pairs and splitting. The torus of this same parameter gives the scalar of the inducing representation at the evaluation of each indicated split central cocharacter on minus one.

For the special group and both wing models all split central cocharacters are allowed. In a full block flag with a split residual plane the final coordinate must vanish. In this case the last interval of the standard parameter records two characters of the plane and need not come from a general linear factor of the inducing representation. The returning sum has the requisite vanishing under the last-axis symmetry of full relative actions.

The construction combines the flag chart description of the weight spaces with evaluation of single general linear scalars in the corresponding matrix product. The Artin determinant relation identifies those scalars, and signed block elimination extends the identities over the support of the cocharacter. This statement supplies the scalar and parameter data. It makes no assertion about analytic continuation or composition of intertwining operators.
