# Continuation of coefficient equations in the compact model

Let `P` be a rational family of operators (`RationalFamily ρ η θ θ'`, module
`NormalizedIntertwining/Basic`) between normalized inductions, with parameters
`t : ι → ℂ`. At a regular parameter its value is `P.value t = (P.denAt t)⁻¹ • P.num t`.
Let `J t` and `L t` be linear forms on the source and target inductions, entire on flat
sections: for every fixed vector `v` at the parameter zero, `t ↦ J t (v transported to θ t)`
is entire (`extendParameterEquiv`), and likewise for `L`.

## Result

`continuedCoefficientEquation`: let `a`, `b` be entire functions and `U` a nonempty open
set of regular parameters. Suppose the coefficient equation
`a t * L t (P.value t f) = b t * J t f` holds for all `t ∈ U` and all `f`. Then it holds
at every regular parameter `t` and for every `f`.

## Proof

The private lemmas `isEntireFamily_transportedNumerator` and
`isEntire_numeratorFunctional` show the following. Each numerator, applied to a flat
section and transported back, is a finite sum of fixed vectors with entire scalar
coefficients. The proof goes through the compact-chart numerator of the presentation and
an algebraic left inverse of compact restriction. Evaluating against `L` therefore gives
an entire scalar.

After multiplication by the presentation denominator, the equation on `U` becomes the
vanishing on `U` of the entire function
`E(u) = a u * L u (P.num u (v u)) - P.denAt u * (b u * J u (v u))`, for a flat section
`v`. The identity theorem extends `E = 0` to all parameters. Dividing by the denominator
gives the equation wherever `P` is regular.

## Origin

This is the meromorphic continuation step of Shahidi's local coefficient: the relation
(0.3) of Shahidi (1984), printed page 72, is first obtained where the integrals converge and
then continued as an identity of rational functions in `q^{-s}`.
