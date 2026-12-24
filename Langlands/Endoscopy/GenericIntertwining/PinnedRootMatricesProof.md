# Computing the coefficients in a pinned basis

`pinnedRootMatrices` proves `PinnedRootMatricesStatement`. A signed permutation
preserves the dot product by cancellation of the two signs and reindexing the
sum. Since split central cocharacters are fixed and the positive system is
stable, the diagram induces a map `onLines` of each weight fibre to itself.
The coordinate formulas make it an involution.

For a nontrivial character choose one element outside its kernel. Applying
its action twice to a basis vector returns that vector since the square of
the element belongs to the kernel. Cancelling the nonzero basis vector proves
that the two coefficients multiply to one. If the character is trivial one
may give every line the required fixed-line coefficient, whose square is one.

In the unitary model $E_{ij}$ goes to
$-(-1)^{j^*+i^*} E_{j^*i^*}$. Negative reversal on the root indices gives
exactly the same permutation. If the root is fixed, evaluating the equality
of roots at $j$ forces $j=i^*$. Thus the exponent is $n-1$, giving the
negative sign precisely for odd $n$.

In the orthogonal model the exchange is an involution, so a matrix unit goes
to the unit with both indices exchanged. Since $i<j$, the exchange leaves
both copies of $i$ unchanged. It toggles the label $b$ of the vector exactly
when $j$ is the last coordinate, as does the diagram on the corresponding
root. The coefficient is always one. In both matrix computations injectivity
transfers the identities to the given representation.

In the split case take the identity and coefficient one. The odd unitary
condition would imply that the constant vector of ones on a nonempty index
set equals its negative, which is impossible.
