# Detecting the surviving twists in the ambient unit

`Unramified.HyperspecialClassSupportStatement` specializes the support
argument of Waldspurger, *A propos du lemme fondamental pondéré tordu*,
§5.4, p. 153, (1), to the level and twisted space of `InducedRegular`.
The group called \(G\) in the declaration plays the role of the Levi
in (1). It is connected reductive over a characteristic-zero
nonarchimedean local field, has a reductive integral model, and satisfies
`WaldspurgerGroupBound`.

For `HyperspecialTwistData` \(T\), the rational twisted Levi is the left
coset of the rational points through `T.origin` in the geometric twisted
space. `RationalLevi` specifies a faithful realization of this coset in
the ambient space preserving the chosen origins and the two translations.
The map on groups identifies \(G(F)\) with `P.M`, and the inverse image
of the ambient hyperspecial subgroup \(K\) is the integral subgroup of
the model. The statement identifies the image of the coset, detects
membership in `T.unit` by membership in `P.R.coset`, and asserts stability
and equivariance under rational conjugation.

`AmbientUnitPosition` gives the good position hypotheses used for the
projection. The origin normalizes the unipotent and Levi subgroups in
the sense of the two right translation inclusions. The Levi normalizes
the unipotent subgroup \(U\), the ambient group is \(K U M\), and
\(um\in K\) implies \(m\in K\) for \(u\in U\), \(m\in M\). In a
Hausdorff topological group realizing the twisted space, one member of
the hyperspecial coset must have a positive power prime to the residue
characteristic in the image of \(K\). A prime-to-\(p\) torsion member
suffices. The same power condition then holds throughout the coset
because its members normalize \(K\).

For \(y\in Y_\eta\), suppose a rational ambient element \(\delta\) has
a twisted Jordan decomposition whose prime-to-\(p\) factor is the image
of \(y\eta y^{-1}\), with \(\eta=\texttt{T.base}\). If any ambient
conjugate of \(\delta\) lies in the twisted hyperspecial coset, then
`twistSurvives` holds for \(y\). Indeed the Jordan extraction in the
unit gives the same membership for the conjugate of the prime-to-\(p\)
factor. The Levi projection in (1) supplies a Levi conjugator, and the
intersection property translates this into membership in `T.unit`.
The convention `B.conj g` acts by \(g^{-1}\) on the left, so the
transporter in the survival test uses the inverse of that Levi conjugator.
