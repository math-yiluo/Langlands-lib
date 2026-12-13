# The centre on smooth Cartan numerators

`IsRegularCartanChart` records the hypotheses of the pointwise radial identity on a set of slice coordinates. The chart has the form $x\mapsto b\chi(x)$ for a smooth homomorphism from a real vector space. Its complexified tangent identifies that space after complexification with the Cartan algebra. The adjoint action fixes the Cartan and has prescribed eigenvalues in a sorted weight basis, with eigenvalue one allowed only at zero real weight. Openness is imposed separately when forming smooth sections.

`sectionEvaluation_radialSymbol` evaluates a constant coefficient operator on any section represented locally by the denominator times a conjugation invariant test function. The proof recovers the germ from its section evaluations and applies `rightEnvelopingSliceEvaluation_center_mul_denominator_at`. This adapts the argument in `exists_sum_exp_of_cartanRadialEquations` to avoid any regularity condition on the **parameter**.

`exists_invariant_numerator` constructs the section from local representatives satisfying the central equations. Invariant symbols come from the centre by `exists_cartanRadialSymbol_of_weylInvariant`. Evaluation at the parameter gives the prescribed scalar by the Verma character formula with the half sum subtracted.

`cartanRadialSymbol_primaryProjector` follows by evaluation at every parameter, since the parameter character is an algebra homomorphism. Consequently `sectionEvaluation_radialTranslation` evaluates the translated numerator by differentiating a local representative of the product with the finite exponential sum. The proof uses the evaluation of each exponential multiplier and the pointwise radial identity with the projector polynomial formed in the centre.
