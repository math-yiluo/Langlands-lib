# Passing the coefficient assertions through finite sums

`System.Parameters.parameterReduction` proves
`System.Parameters.ParameterReductionStatement`. It assumes the three
localization identities of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.1.12, pp. 772–774. For each of
\(A,A^{\mathcal E},SA\), `SumsOn` gives the class distribution as the
sum of the parameter distributions over
\(\{x\mid\operatorname{loc}_V(x)=\chi_V(O)\}\). Only finitely many
summands on this fibre are nonzero. The fibre itself may be infinite.
The identity for \(SA\) concerns quasi-split inner occurrences.

For a test in the kernel of the stable quotient,
`Input.stable_of_sums` writes the class coefficient as the finite
sum over the support of the parameter coefficients on its fibre.
Each summand vanishes on this test by VII.1.10(ii), p. 769. This
proves stability as in VII.3.4, p. 791.

For two occurrences with adjoint-conjugate hyperspecial choices,
`same_sum` identifies the test spaces, parameter types and fibres
using the equality of test coordinates in `RelatedLevels` and the
equalities in `SameParameters` at the same class. After these
identifications, the level assertion in VII.1.10(ii) identifies the
two functions of the parameter pointwise. Their sums therefore agree.
This proves VI.5.2(1), p. 694, and completes VI.5.2.

For the endoscopic equality, `atClass` uses `finsum_mem_congr` to
replace each term on the fibre by its invariant counterpart. The two
localization identities give VI.5.4, p. 696, at that class. This is
the step used in VII.3.5, p. 793, when the fibre contains only
nonexceptional parameters. No equality away from the fibre is needed.
Assuming VII.1.10(i), p. 769, gives the pointwise equalities for every
fibre and hence VI.5.4 for every class.
