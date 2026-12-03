# Scalar values on the small centre of a Kazhdan–Patterson cover

`scalarPowerLift` evaluates the cocycle section at the scalar matrix with entry `a ^ e`.
The coefficients have exponent dividing `e`. Commutators of a lift of the scalar matrix
with entry `a` belong to this central coefficient group, so its `e`-th power is central.
Multiplying by a coefficient gives the indicated section lift, which is therefore central.
Its determinant after projection is `a ^ (e * r)` in rank `r`.

`scalarPowerClassValue` takes a rank together with a smooth complex isomorphism class
for the given cocycle family and its local splitting topologies. On a nonzero carrier
with scalar action at the lift, it returns the unique scalar giving that action. It
returns zero on the zero representation and when the lift acts nonscalarly. An
intertwining equivalence transports both scalar action and nonzeroness, so the value
is defined on isomorphism classes. For irreducibles of a locally split cover with
countable coefficient group, the central-character theorem supplies a nonzero scalar
and its action on every vector.

A real determinant twist multiplies this scalar by the prescribed power of the normalized
absolute value of the determinant. Twisting by a determinant character of order dividing
`e` preserves the scalar, since the determinant is an `e`-th power. In the corresponding
weak-equivalence lemma, `e` is nonzero in the base field. These are the scalar actions
on the small centre used for the weak equivalence of Kaplan, Lapid, and Zou, Definition 4.2,
Remark 4.4 and (4.3c), pp. 1062–1064. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
