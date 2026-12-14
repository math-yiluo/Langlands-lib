# Fixed vectors at one finite adelic level

This module gives two ingredients for bounding the dimension of spaces
obtained by applying finite tests to spherical vectors.

## A finite-dimensional bound in a completion

Take an operator unitary form with first action $\rho$ of a topological
group and second action $\kappa$ of a group $C$. At an open subgroup $L$
of the first group, `kpJointLevelSpan` is the image in the completion of
the range of `KFiniteDual.evalSum` on the joint multiplicity space for
$L$ and the trivial representation of $C$ on $\mathbb C^1$. Joint
admissibility makes this space finite-dimensional by finiteness of the
multiplicity space and preservation of finite dimension under linear maps.

Under `JointVectorRecovery`, this span contains every vector of the
completion fixed by $L$ and $C$. Indeed, such a vector is smooth in the
first variable and its orbit in the second is a singleton. Recovery gives
a preimage $v$ on the algebraic carrier. Equivariance and injectivity give
both invariances of $v$. The map $z\mapsto z_0v$ belongs to the joint
multiplicity space and evaluates to $v$ on the constant vector $1$.

## Passing from local subgroups to the finite adeles

For general linear groups over a number field, `kpLinearJointLevel` is
the standard integral subgroup intersected with the inverse images of
specified open subgroups at the places in a finite set $V$.
`kpLinearJointLevel_fixed` assumes that one vector has continuous orbit,
is fixed locally by the specified subgroups on $V$, and is fixed locally
by the integral groups elsewhere. It is then fixed by this open level.

The stabilizer is closed and contains every individual local insertion of
a component of a level element $d$. In each basic neighborhood of $d$,
multiply those insertions at the finitely many places where the neighborhood
specifies local conditions. The product agrees with $d$ there and is the
identity elsewhere. Thus the neighborhood meets the stabilizer, proving
the assertion by closedness. This argument uses the basic neighborhoods
of the restricted product and needs no smoothness assumption on the vector.
