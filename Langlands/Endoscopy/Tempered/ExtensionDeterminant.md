# A common determinant equivalence for the inducing data

The theorem `extensionDeterminant` proves `ExtensionDeterminantStatement`.

## Block determinant compatibility

The proof first evaluates the block inclusion on a quotient representative
with `BlockInclusion.inclusion_mkQ`. `BlockInclusion.det_pad` then computes
the ambient determinant of the padded vector as the residual determinant,
since `keeps` identifies the dimension at every retained place.

## The split $O(0)$ endpoint

Suppose $y = q.\mathrm{residual}$ has $y.G = \mathrm{splitEven}\ 0$. Choose
the original inducing class $d = c$ and the identity map. By
`TrivialEndpoint` the residual group has a single point, so the residual
projection of every element of the parabolic is the identity, which lies in
the identity subgroup. The character $\chi$ is therefore $1$ on the
parabolic, and covariance holds trivially.

The private lemma `ExtensionDeterminant.zero_det` shows that every residual
determinant vanishes at this endpoint. The degree of $y$ is zero, and it is
the sum of the dimensions of the blocks of $y$. Every good block occurs among
these blocks and has positive dimension, so there is no good block. Hence
every residual occurrence vector $s$ is zero and $\det(s) = 0$. The parity
character at $0$ is $1$, so the sign formula reads $A_c = A_c$.

## The remaining case

By the presentation at $x$, temperedness at $x$ means that every block of
$x$ has Arthur dimension one. The residual blocks occur among the blocks of
$x$, so by the presentation at $y$ the residual parameter is tempered.
Positivity of the number of GL places makes the presentation
proper. Its strict `smaller` inequality permits the use of ECR2 at the
residual key.

The first alternative of `ResidualComponent B y 0 1` contradicts the even
orthogonal kind. The second supplies a determinant character $\delta$ of
the residual group, a determinant twist and its action on the residual
packet, with a permutation of the residual occurrences. Choose an occurrence
$j$ of the given residual class $c$, and take for $d$ the class of the
permuted occurrence. By `ResidualCount.actualTwist` there is an
intertwining equivalence from the model of $c$ twisted by $\delta$ to the
model of $d$. The equivalence $e$ is its underlying linear equivalence
tensored with the identity on the GL tensor product.
`ExtensionDeterminant.inflate` proves parabolic covariance on pure tensors.
It uses that $\chi$ restricted to the parabolic equals $\delta$ at the
residual projection, and it extends to all vectors by additivity.

This choice of $d$ and $e$ precedes the choice of $w$ and $s$. Fix a covered
pair. `CoTempered.leviProduct` yields the product trace identity.
Multiplicity freeness makes the pairing constant on each support fibre. So
`LeviFactors.scalarAt_sign` shows, for every residual occurrence $k$, that
the extension at the class of $k$ equals the sign of $k$ at $s$ times
`Y.levi w`. That operator is the signed GL operator tensored with the
identity on the residual representation. The weight condition of the packet
action relates the sign of the permuted occurrence to the sign of $j$: they
differ by the parity character at $\det(s)$.

Finally `ExtensionDeterminant.transport` shows that `Y.levi w` commutes with
$e$. The two maps act on different tensor factors, so this holds on pure
tensors and then by additivity. It moves the two scalars through $e$, which
proves the sign formula.
