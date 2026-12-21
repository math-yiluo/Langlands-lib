# Local conjugacy at a long nilpotent string

In the orbit separation step for the Fourier germs in `HoweModelStatement`,
the unitary case uses a single Jordan block. In the even orthogonal case
the longest block leaves one extra dimension. The following auxiliary
statement treats the underlying linear maps in both cases before imposing
the isometry condition.

Let $F$ be a Hausdorff topological field and $X$ a matrix of size at most
$n+2$ with $X^{n+1}=0$ and $X^n\ne 0$. Then `LongStringSectionStatement`
gives a matrix function $P(Y)$ tending to the identity as $Y$ tends to $X$.
For all sufficiently close $Y$ satisfying $Y^{n+1}=0$ it satisfies
$YP(Y)=P(Y)X$. In particular, the exponent bound is imposed on the nearby
matrix as well. Only continuity at $X$ is required.
