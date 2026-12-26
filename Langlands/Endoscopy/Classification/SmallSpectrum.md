# An operator of order three conjugate to its inverse

This is a linear algebra lemma for the two commuting special linear factors
in the nonarchimedean parameters of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§1.5. The argument comes from considering a diagonal element of order three
and a Weyl representative. It uses only their indicated operator relations.

`CubicPair T W` on a finite-dimensional complex vector space requires
$T^3=1$, $T\ne 1$, injectivity of $W$, and $TW=WT^2$. The polynomial
$X^3-1$ is separable, so Mathlib's semisimplicity criterion implies that
the eigenspaces of $T$ span. At least one eigenvalue differs from one,
since otherwise the kernel of $T-1$ would be the whole space.

For a nontrivial eigenvalue $a$, the equation $a^3=1$ shows that $a^2$
is distinct from both $1$ and $a$. The map $W$ embeds the $a$-eigenspace
into the $a^2$-eigenspace. Independence of eigenspaces now gives the
dimension bound in `CubicPair.simple`. When the total dimension is at most
three, each nontrivial eigenspace has dimension at most one. The sum of one
such pair already has dimension at least two and is disjoint from the
fixed space, so that space has dimension at most one as well.

`CubicPair.centralizer` shows that any two endomorphisms commuting with $T$
commute with each other under this dimension bound. Each preserves every
eigenspace and hence acts by a scalar on each nonzero eigenvector. The
kernel of the difference of the two products therefore contains a spanning
family.
