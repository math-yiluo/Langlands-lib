# The simple wall kernel and the two radical inclusions

Write $U$ for the positive radical and $U(x)$ for the contracting subgroup of a
lattice point. For a regular positive Borel cocharacter $a$, the cell radical is
$U\cap U(wa)$ and the integration group is $U\cap U(-wa)$. These follow from
`mem_contracting_action` and the opposite Borel identification.

For a simple reflection $s$, the positive indexed roots positive on $sa$ are
exactly those other than the reflected root. Using the coordinate sign tests in
`UnramifiedRootIntersections` twice identifies the cell radical with the contracting
group of a point in the relative interior of that simple wall. Thus $U$ normalizes
it. If the simple root is positive on $va$, it is positive on $-sva$ and every
positive root positive on $-va$ is positive on $s^{-1}a$. This gives the two
inclusions in `length_inclusions` for the order of factors used for the integrals
of Casselman (1980), §3, pp. 397–399.

`factor_cell` uses the rational unipotent Weyl factorization from the opposite open
cell on the inverse of an element of $U$. Inverting again gives the cell radical
factor on the left and the integration group factor on the right.
