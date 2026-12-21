# The matrix trace and square conjugation

`matrixModulus` proves `MatrixModulusStatement`. Let $b$ be an invertible
symmetric or skew-symmetric matrix over a nonarchimedean local field of
characteristic zero. The group $G$ consists of isometries of $b$ and contains
all its determinant-one isometries. The proof uses this inclusion twice.

* For a unipotent matrix $u$, the characteristic polynomial of $1-u$ is a
  power of $X$ by nilpotence. Evaluation at $1$ gives $\det u=1$. Thus every
  unipotent isometry lies in $G$, as required by `skewConjugation`.
* Taking determinants in $z^t b z=b$ and cancelling $\det b$ gives
  $\det(z)^2=1$. Near $1$, continuity excludes $-1$ as a value of the
  determinant. Consequently the image of $G$ near $1$ is exactly the
  isometry locus, as required by `traceModulus`.

The proof uses the norm from the valuation and the maximum norm on matrix
entries. The ultrametric inequality makes this matrix norm submultiplicative
and the inherited metric on the skew subspace $V$ ultrametric. The embedding
of $G$ in matrices factors through the open embedding of the unit group.

Transpose gives the anti-involution. The matrix trace is cyclic, invariant
under transpose, and zero on nilpotents. Testing against all matrices detects
zero by the trace pairing. For a nilpotent $x\in V$ and $t\in F^\times$,
`skewConjugation` therefore supplies $g\in G$ with $gx=(t^2x)g$.
Multiplication by $g^{-1}$ on the right gives $g\cdot x=t^2x$. The same
conjugation formula shows that the action on $V$ preserves addition and
commutes with field scalars.

With these inputs `traceModulus` gives `OrbitModulus`. The Haar character
of conjugation on the stabilizer of $x$, divided by that on $G$, is the
$d$-th power of `distribHaarChar F t`, where $d$ is the rank of
$y\mapsto xy-yx$ on $V$.
