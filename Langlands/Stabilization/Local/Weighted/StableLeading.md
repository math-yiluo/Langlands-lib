# A central expansion with one coefficient left to lift

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.1.2, pp. 315–317, treat the unipotent fibre for an
untwisted quasi-split group. After the reduction to the groups $G_J$,
the only ambient coefficient whose stability still needs proof is
the one for the maximal lattice. The data here isolate this step for
any stable semisimple fibre admitting the same expansion.

For a `StableCentralChart` $A$ the test pairing induces a map from the
ordinary induction quotient to the dual of ambient tests.
`InductionLift` says that a class with stable induced distribution
has a stable representative. It is the input of I.5.13, p. 147, in
these quotient coordinates, including the identification of the
induction kernel with the annihilator used in the chart. `LiftAt`
asks for a lift of an individual $\sigma_J(v)$ after tensoring with
the rational logarithmic class space. `LiftMap` is the space of
linear maps to the corresponding tensor product with the stable
quotient.

`LeadingDevelopment` records a development of II.3.7 on a chart of
positive relative rank. The numerator roots are also the roots used
to specify the walls. The greatest lattice belongs to the class set
and contains every root. Lifts are supplied only for the other ambient
classes. The remaining data give the stable coefficients in strictly
intermediate Levi spaces and the testwise expansion with constant
term the original stable weighted integral. In the unipotent case
the lower lifts come from the projection formula of III.1.2(i) and
induction. Their construction is separate from this definition.
