# Series evaluation of a functional

Let $M$ be a Witt module with semilinear $F,V$ satisfying $FV=VF=p$, with
$V$ twisted by inverse Frobenius, and suppose every element is killed by some
power of $p$. For a Witt-linear functional $u$ to the field covectors and
$x\in M$, `seriesEval` realizes the matrix `entry` as a full covector over the
truncated series ring. The construction uses `WittSumsStatement` over the
perfect ground field. It implements the diagonal series idea from Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter III §5.2, pp. 155–157.

The bound on the order of $x$ cuts off the matrix in a quadrant. The diagonal
starting at $(i,j)$ is the lift of $((V^*)^i u)(V^j x)$ by `entry_diagonal`.
Here $V^*$ denotes `dualV`. Thus `partialEval` adds the first $n$ diagonals
from each of the two axes, with the origin assigned to the first axis.
Their limit is the unique expansion of the matrix.

Each summand is additive in either argument. On the second argument, the twist
from $V^j$ is precisely the scalar twist in `lift_smul`. Uniqueness of limits
therefore gives linearity in $x$ and additivity in $u$. Applying the diagonal
operator identities gives compatibility with $F,V$ on $x$ and with dilation
for `dualV` on $u$. Finally `seriesEval_comp` follows by comparing entries
under a linear map commuting with both operators.
