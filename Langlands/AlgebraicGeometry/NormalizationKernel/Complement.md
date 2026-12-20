# A linear complement for unit translates

For the conductor calculation in `NormalizationKernelStatement`, let
$i:A\hookrightarrow B$ be an inclusion of finite dimensional commutative
algebras over an algebraically closed field $k$. The aim is to normalize a unit
$u$ of $B$ by multiplication with a unit of $A$. The linear algebra in
`exists_transverse_complement` gives a subspace $C$ complementary to $i(A)$
which meets each $u i(A)$ trivially. Thus each translate meets $1+C$ in
exactly one point, by equality of dimensions. The theorem also proves that
if $u i(a)$ lies in this affine slice, then $a$ is a unit.

First minimize the dimension of an ideal $J$ of $B$ with $J+i(A)=B$.
Every element of $J\cap i(A)$ is nilpotent. Indeed, if a character to $k$
does not vanish on such an element, intersect $J$ with its kernel. Subtracting
a multiple of the element preserves the sum condition and lowers the dimension.
The nilpotence conclusion follows from `StabilizerImageDichotomy.isNilpotent_of_forall_algHom`.

We choose $C$ inside $J$ by induction down a flag of subspaces stable under
all units of $B$. A stable hyperplane $H$ in any nonzero such space is the
kernel of a common eigenvector in the dual, by
`AlgClosedCommutativeTrigonalizable.exists_common_eigenvector`.
If $i(A)\cap J$ supplies a vector outside $H$, the complement found inside
$H$ already suffices. Otherwise add to it the span of any vector in $J$
outside $H$. In this case a vector of $u i(A)$ lying in $J$ must lie in
$H$, by stability under both $u$ and its inverse. This proves transversality.
Finally write $u=i(c)$ modulo $J$. If $u i(a)-1\in C$ then $i(ca-1)$
belongs to $J\cap i(A)$, so $ca-1$ is nilpotent and $a$ is a unit.
