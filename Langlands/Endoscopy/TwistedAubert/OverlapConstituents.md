# Detecting overlap by common irreducible constituents

This module derives a criterion for `SupportExchange.VanishingOverlap`
from the subquotient calculus of smooth representations. Its intended use
in the geometric comparison of AGIKMS, arXiv:2410.13504v3, §4.3, pp. 84–86,
is to distinguish grades by restricting to one row of the target Levi.

Suppose $f:W\to A$ and $g:W\to B$ are maps of smooth representations
and $A,B$ have no common irreducible subquotient (`Separated`). Set
$Q=W/(\ker f+\ker g)$. The quotient map kills both kernels. Applying
`SmoothRep.isSubquotient_of_ker_le` twice exhibits $Q$ as a subquotient
of each target. If $Q$ were nonzero, it would have an irreducible
subquotient by `RenardIrreducibleExistence.exists_irreducible_subquotient`.
Transitivity would contradict separation. Thus every $x$ is a sum of a
vector killed by $f$ and a vector killed by $g$. This proves
`Separated.split` without a finite-length assumption.

For a filtration with upper steps $U_i$ and operator $T$, take
$W=U_i\cap T^{-1}U_j$. Use the grade projection at $i$ for $f$ and the
grade projection at $j$ after $T$ for $g$. We allow two homomorphisms
$a,b:H\to G$ such that $T\rho(a(h))=\rho(b(h))T$. Then the intersection
is invariant for the first action, and the second map takes values in
the restriction along $b$. With smoothness of the three indicated actions
and separation of the two restricted grades, the splitting above gives
the correction in `VanishingOverlap.of_separated`.
