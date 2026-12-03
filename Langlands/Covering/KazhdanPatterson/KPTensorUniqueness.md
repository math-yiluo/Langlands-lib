# Uniqueness by twists from block scalars

`nonempty_iso_of_isGenuineMetaplecticTensorProduct` proves uniqueness for a fixed family of
irreducible genuine smooth block representations and a fixed ambient central character.
It assumes the Kazhdan–Patterson torus laws for the ambient and twisted block cocycles,
skew symmetry of the pairing and that its radical is the subgroup of `e`-th powers. The
coefficient group is countable and killed by `e`.

Let \(G\) be the covered Levi, \(N\) its determinant-power subgroup, and \(Z\) the copy
of the centre of the ambient cover in \(G\). `blockScalarTwist` maps each tuple of block
scalars to a character of \(G\) by evaluating the faithful coefficient character on the
commutator with a lift of that tuple. This is a homomorphism in the tuple. Conjugation
by the lift implements the twist on every genuine representation. The characters are
trivial on \(Z\) by centrality and on \(N\) by the block-scalar commutator formula and
the exponent relation.

For `mem_sup_of_blockScalarTwist_eq_one`, write \(d_a\) for the block determinants of a
point in \(G\), \(d=\prod_a d_a\), and \(\lambda=d^{2c+1}\). If all the characters take
value one, evaluation on one scalar block at a time gives
\(\lambda^{r_a}/d_a\in (F^\times)^e\) by faithfulness, skew symmetry and the radical
condition. The product of these ratios is \(\lambda^r/d\). Raising this last ratio to
the power \(2c+1\) gives \(\lambda^{r(2c+1)-1}\), an \(e\)-th power. The cover centre
criterion then puts the lift of the scalar \(\lambda I_r\) in \(Z\). Dividing by this
lift leaves an element of \(N\). Thus the common kernel is \(ZN\).

`exists_coveredLeviPowerRestriction_intertwining` produces a nonzero intertwiner of the
two power restrictions. `nonempty_equiv_of_separating_twists` combines that map, the common
scalar action on \(Z\), and the separating family on the finite abelian quotient \(G/ZN\)
to give a representation equivalence. Fullness of the genuine smooth subcategory turns this
equivalence into the desired isomorphism.

The block commutator and centre argument uses the formulas of Kaplan–Lapid–Zou, and the
result agrees with their comparison of twist orbits at fixed ambient central character.
[Kaplan–Lapid–Zou, (4.3b), (4.3d), Lemma 4.3 and Remark 4.4](https://doi.org/10.1090/ert/659)
