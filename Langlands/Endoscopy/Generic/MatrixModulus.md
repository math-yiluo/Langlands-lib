# Moduli for nilpotent orbits of matrix isometry groups

`MatrixModulusStatement` supplies the `OrbitModulus` input of `HoweModelStatement`
for a class of nilpotent orbits relevant to AGIKMS (arXiv:2410.13504v3,
Appendix D.3, pp. 183–184). It combines the trace pairing calculation
with square conjugation, independently of regularity.

Let $F$ be a nonarchimedean local field of characteristic zero, and let $b$
be an invertible symmetric or skew-symmetric matrix on a finite index set.
Let $G$ be a subgroup of the invertible matrices with the induced topology,
locally compact and second countable with its Borel measurable structure.
Suppose $G$ consists of isometries of $b$ and contains all determinant-one
isometries. Let $V$ be the space of matrices with $y^t b+by=0$, equipped
with the conjugation action of $G$.

For any nilpotent $x\in V$ set $d$ equal to the rank of the map
$V\to\operatorname{Mat}(F)$ given by $y\mapsto xy-yx$. Then for each
$t\in F^\times$ some $u\in G$ conjugates $x$ to $t^2x$. Conjugation by
$u$ preserves the stabilizer of $x$. Its Haar character on the stabilizer
divided by its Haar character on $G$ is the $d$-th power of
`distribHaarChar F t`, in the conventions of `OrbitModulus`.
