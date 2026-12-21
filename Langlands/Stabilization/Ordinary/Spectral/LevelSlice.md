# Recovery of a central projection from its restriction to a level

The central-character expansion in Arthur, *A stable trace formula I*,
§3, (3.6), p. 40, uses the outside unit. For the comparison of coefficients
in *A stable trace formula III*, §9, pp. 131–132, this module derives a
sufficient condition for realizing a projected norm-one test in that form.

Let $A$ be a `CentralDatum` for an affine group scheme $G$ locally of
finite type over a number field $F$. Write $H=G(\mathbb A_F)^1$, $Z=A.Z$,
$D=\texttt{CentralFibre.domain}\ Z$. Fix a level $L$ with places $V$ and
compact open subgroup $K$ in the group away from $V$. In particular the
central character is trivial on the intersection of $K$ with the outside
centre, and keeping just the coordinates in $V$ preserves $Z$.

`levelInclusion` inserts identity coordinates outside $V$ and
`levelSlice` restricts the projection of $f\in A.D.\mathrm{normOne}$ by
this map. Under the additional hypothesis that $D$ is closed,
`levelSlice_mem_continuous` proves that the slice is continuous,
transforms by the inverse local central character and has compact support
modulo the local centre. The first two properties follow by restriction
of `height_project_mem`. For the third, take a compact set of global
representatives, project to the $V$ coordinates and intersect with the
closed local height domain. Projection of a central translate differs
from the projected representative by a local central element, by the
splitting property of the level. The resulting product of the local
centre and the compact set is closed, so it contains the topological
support as well.

`FitsLevel L f` requires the outside coordinate of every point of the
nonzero set of $f$ to lie in $K$, and requires right $K$-invariance of
$f$. Compactness of the subgroup makes its elements have height zero.
The identity `project_eq_extend_levelSlice` under these two conditions
uses the integral defining the projection in two ways.

* Right $K$-invariance passes through the integral by using the same
  central shift at $x$ and $xk$.
* If the projected value at $x$ is nonzero, some central translate of
  $x$ has nonzero value under $f$. Its outside coordinate lies in $K$,
  so the outside coordinate of $x$ lies in $K Z^V$, where $Z^V$ is
  the outside centre.

Off this product both sides vanish. On the product write the outside
coordinate as $kz$. The remaining coordinates belong to the local height
domain. Central equivariance and right invariance give the slice times
$\zeta(z)^{-1}$, exactly the extension by the outside unit.
`exists_adelic_of_fitsLevel` combines the two results to produce an
element of `L.space` with the specified projection as adelic extension.
The existence of a level satisfying `FitsLevel` is a separate question.
