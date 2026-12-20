# The full elliptic centralizer in SL₂

Let $F$ be a number field, $d\in F$ a nonsquare and
$E=F[\eta]/(\eta^2-d)$. In §2, p. 728, Labesse–Langlands pass from a
Cartan subgroup of $\mathrm{SL}_2$ to the commutant in the matrix
algebra, with determinant given by the norm. `TorusModel d` records
the scheme data for this calculation in the nonsplit case. Its single
maximal torus inclusion has domain
`WeilGm.normOneCommGroupScheme` for $E/F$. For each rational unit
$z=a+b\eta$ of norm one there is a section whose matrix over every
$F$-algebra is the scalar extension of
$$
\begin{pmatrix}a&b\\db&a\end{pmatrix}.
$$
These are the coordinates of [`embed`](../../../Endoscopy/EllipticSL2/Matrix.md)
used in the [classification by determinants](Determinant.md).

If $b\ne0$, the range of the inclusion represents the full centralizer
of this section as a subgroup functor. Indeed, $b$ remains invertible on
every test algebra, so commuting with this matrix is equivalent to
commuting with the matrix of $\eta$. The commutant consists of matrices
of the displayed shape, and their determinant is $a^2-db^2$. This
calculation works even over rings with nilpotents. The model requires
the image subgroup and does not choose a parametrization of the
inclusion on points beyond these conditions.

`RealizationStatement` asserts that the group scheme is quasi-split and
simply connected and that such a model exists for every $d$ as above.
In `TorusModel.choice` both the derived inclusion and the covering map
are identities with `IsSimplyConnectedDerivedCover` required in the
model. Thus in Kottwitz §§6.1–6.2 one can use the group itself as the
quasi-split form, with identity twisting. The statement requires for
every model that the projection from the actual preimage torus to the
maximal torus is an isomorphism. This is the projection from the
pullback along the composite of the two identity maps and supplies
the geometric hypothesis of the fixed-point calculation in §6.5.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, pp. 728–729, for the Cartan subgroup and norm description.
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§6.1–6.2, p. 381, and §6.5, p. 382, for the two centralizers
  and the map from the preimage torus.
