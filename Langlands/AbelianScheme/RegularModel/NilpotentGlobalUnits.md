# Units of a reduced proper fibre in characteristic zero

`globalUnits_surjective_of_proper_reduced_charZero` concerns a separated scheme
\(X\) and a nilpotent closed immersion \(i : Y \to X\). Here \(Y\) is reduced and
proper over a field \(k\) of characteristic zero, and \(X\) lies over a ring
\(R\) mapping onto \(k\) compatibly with \(i\). The lemma shows that every global
unit of \(Y\) lifts to a global unit of \(X\).

The global functions of \(Y\) form a finite reduced \(k\)-algebra. Hence the
minimal polynomial \(P\) of a unit \(v\) is squarefree. Since \(k\) is perfect,
\(P\) is separable, and a Bézout relation between \(P\) and \(P'\) shows that
\(P'(v)\) is a unit. Lift \(P\) to a monic polynomial over \(R\) and push it to
the global functions of \(X\). On every affine open \(U\) of \(X\), the restriction
\(\Gamma(X, U) \to \Gamma(Y, i^{-1}U)\) is surjective with nilpotent kernel. So
`existsUnique_simpleRootLift` gives a unique root lifting the restriction of
\(v\), and this root is a unit. Uniqueness on intersections of affine opens,
which are affine because \(X\) is separated, makes these local units agree.
They glue in the unit sheaf to a global unit restricting to \(v\).
