# Degree and occurrence in coinduction at finite index

These lemmas concern the induced representations compared in
Bushnell–Kutzko (1993), (5.1.14)–(5.1.19), printed pp. 163–165.
Coinduced functions are determined by their values at representatives
of the right cosets of the inducing subgroup. At finite index this
identifies the carrier with a finite product of the inducing space.
Its dimension is the subgroup index times the original dimension.
Postcomposition with an equivalence of the inducing spaces commutes
with right translation. This allows the coordinate formulas to be
applied with bases on finite complex coordinate spaces and transported
back to the original carriers.
When the inducing subgroup is open and its representation is smooth,
each coinduced function has a common open stabilizer. Conjugate an open
stabilizer of each coset value by the corresponding representative and
take the finite intersection.

The occurrence lemma uses the Mackey decomposition of maps into a
restricted coinduction. Conjugation identifies the subgroup in the
intertwining-space definition with the stabilizer of the corresponding
double coset. A nonzero map on that subgroup gives a nonzero component in
the Mackey decomposition, extended by zero at the other double cosets.

`exists_intertwines_of_intertwiner_to_coind` is the converse. A nonzero map from a
representation of `Q` into the restriction to `Q` of a coinduction from `P` comes from an
intertwiner at some element. Its Mackey coordinates at a full set of double-coset
representatives are not all zero, and a nonzero coordinate at a representative `x` is,
after the same identification of subgroups, a nonzero element of the intertwining space
at `x`.
