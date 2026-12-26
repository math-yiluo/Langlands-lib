# Interior points of an affine projection image

Let $K$ be a complete nontrivially normed field of characteristic zero,
$A$ a Noetherian $K$-algebra which is a domain, and $B$ a finite type
$A$-algebra with the compatible $K$-algebra structure. Write $E$ for the
image of $B(K)\to A(K)$ on algebra maps to $K$, with the pointwise topology.

`ProjectionInteriorStatement` says that there is a single $0\ne t\in A$
such that every point of $E$ where $t$ is nonzero belongs to the interior
of $E$ in $A(K)$. In particular, for $A$ a polynomial ring in finitely many
variables, the set $E\setminus\operatorname{int}(E)$ lies in a polynomial
zero set. The assertion concerns points in the image. It gives no bound
on points of the topological boundary outside the image.

This is a derived geometric lemma motivated by ordinary induction in
Arthur, *A stable trace formula I*, §2, pp. 30–34. For example, an affine
incidence variety recording conjugators from $xu$ to a fixed element projects
to the locus of radical parameters $u$ in that conjugacy class. The lemma
isolates the generic openness step for such images. Passing from exceptional
zero sets to a Haar measure assertion is a separate step.
