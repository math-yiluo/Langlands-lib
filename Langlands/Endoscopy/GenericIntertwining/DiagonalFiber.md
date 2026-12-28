# A full Jacquet cell on an unramified line

This is a sufficient condition for a rank-one input to the reduction of
AGIKMS v3, Theorem 1.8.1, §§2.1–2.3 and §2.7. The operator uses the
quotient integral in §1.7, pp. 24–25. The two scalar Jacquet functionals
are as in §1.8, p. 27. They are given by continuation on the same line
and may come from different regions of convergence.

`DiagonalData` specifies the Levi membership of a diagonal \(m(x)\), the
eigenvalue \(\chi(x)\) of the inducing functional at the base point and
the height identity
\[
  -\langle d,L(m(x))\rangle\log q=c\log |x|.
\]
Here \(c=n\lambda\) for the positive multiplicity \(n\) of the step and
the slope \(\lambda\) of the parameter. Multiplying the identity by
\(z\) and exponentiating gives the character of the twist in direction
\(d\) at \(m(x)\). Linearity of the functional gives the eigenvalue
\(\chi(x)|x|^{n(\lambda z)}\) in `DiagonalData.eigen`.

`Lift.JacquetLine.FullLine` requires a common measured cell covering the
two radicals, with its inverse long element and pushforward measure
as in `JacquetCell.Full`. It requires a common inducing functional,
smooth at zero, and Iwasawa height data on the source and the pulled
back target. Intersecting the open compact subgroup with the Levi gives
an open subgroup on which the height vanishes. The smoothness proof
restricts a fixing subgroup at zero to this intersection. The two
height pictures supply flat extensions.

`InversionField.FullSplit` specifies one split coordinate and its grade.
`FullUnitary` specifies one quadratic extension, its coordinate with the
self-dual trace-zero measure, and both grades. The unitary base
eigenvalue includes the middle character on the inverse ratio.
`FullSplit.models` and `FullUnitary.models` use `CellCoordinates` to
derive the quotient chart and the two normalized weight laws. The
respective upper bounds on \(\Re(n\lambda z)\) are \(1\) and \(1/2\).
`fiber_of_diagonal` uses the smaller common strip with positive real
part to construct `CellFiber.line` at each such point in the continuation
domain.

Both grade lists use the opposite additive character. Applying
`CellFiber.coefficient` additionally requires `IsSystem`, membership
of the representative in the chosen compact subgroup and realization
of the Weyl integral. That application uses the opposite character
also in the inverse lambda constant, as in (S1′) of revised §2.6.
In (S2′) the inverse lambda constant would use the original character.
The measured embedding, diagonal identity and continuation hypotheses
remain inputs for each application.
