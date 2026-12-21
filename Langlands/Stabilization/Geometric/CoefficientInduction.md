# Induction for the geometric coefficient families

`CoefficientInductionStatement` makes precise the simultaneous induction
in Arthur, *A stable trace formula I. General expansions*, §7, pp. 90–95,
for fixed auxiliary data and invariant coefficients. The unknown lower
coefficients and elliptic sets are determined by the smaller problems.
The order first considers the dimension of the derived group and, at
equal dimension, places the quasi-split case first.

The only support inputs in `CoefficientSystem.Inputs` are local finiteness
of the invariant data, admissible support for the invariant elliptic
coefficients, and bounded preimages for each proper transfer. Under these
hypotheses there is exactly one solution. The support conclusions include
the conditions needed to sum the resulting expansions on each test.
The resulting collection of coefficient cases is closed under the chosen
auxiliaries and admits induction using just those smaller cases.

The statement concerns a fixed system. The arithmetic existence of the
auxiliaries outside the given set of places, transport between systems
of choices, and stability of the residual distributions are separate
questions. In particular, uniqueness here refers to the recursion, without
assuming Global Theorem 1 or its primed version.
