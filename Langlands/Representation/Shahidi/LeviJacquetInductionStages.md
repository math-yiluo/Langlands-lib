# Levi Jacquet functionals for inducing blocks of Whittaker type

`twoBlockInduced_isOfWhittakerType` applies the normalized product theorem
to the actual two-block shape. The positive block sizes and ordered factors
identify this shape with the two factors in that theorem.

For nonzero inducing forms and a supplied scalar additive Haar measure,
`exists_twoBlockLeviJacquetFunctional` extends the open-cell integral
to a Whittaker functional. Its normalized cell test is nonzero. The
Whittaker-type conclusion gives multiplicity one, so the finite-relation
argument identifies the functional with the Levi-stabilized Jacquet integral
on every section. Induced blocks of Whittaker type can therefore be used
as inducing representations in the same normalization.

The open-cell normalization is the Jacquet integral in Shahidi,
*Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984), p. 72, (0.2). The stabilization here uses
compact open additive subgroups above a threshold that are preserved by a
fixed compact open subgroup of the Levi upper unipotent group. Shahidi's
cutoff remark after (1.1), p. 78, concerns every sufficiently large compact
open subgroup of the radical in the setting of §1, where the ranks are equal,
both representations are unitary, and the second is supercuspidal (p. 73).
