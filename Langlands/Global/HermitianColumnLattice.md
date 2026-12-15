# Independent short columns in the adelic plane

Let $B$ be a finite-dimensional rational algebra, $A=\mathbb R\otimes_{\mathbb Q} B$ and $B_f=\mathbb A_f\otimes_{\mathbb Q} B$. The homomorphism `columnDiagonal` sends $B^2$ into $A^2\times B_f^2$ by simultaneous scalar extension. Its range is `adelicColumnLattice B`. The real projection already detects each rational column, giving `columnLatticeEquiv`.

As in the row construction for triples in `HermitianFrameRow` and `HermitianFramePoisson`, `columnRow` extends a basis $b$ of $B^2$ to both factors and combines the resulting coordinates into an adelic row. Scalar extension commutes with taking coordinates of a rational vector. Thus diagonal columns correspond bijectively to rational rows. In particular, the coordinate entries on the lattice take values in the discrete group of principal adeles, proving `discrete_adelicColumnLattice`. The pullback of the row fundamental domain is a fundamental domain of mass one under `columnHaar b`, the additive Haar measure transported from the row. For a simple $B$, `hasSplitLatticePairs_column` applies the product lattice estimate of `AdelicLatticePairs` to these data.

Assume further that every nonzero element of $B$ is a unit. `exists_adelic_short_columns` gives a compact $C\subset B_f^2$ and $R\ge1$ uniform for a real linear equivalence $g$ and a finite continuous additive equivalence $k$ preserving `columnHaar b` jointly. There are rational columns $x,y$ and $s\ge1$ such that $x\ne0$, $y\notin xB$, and
$$
k(x_f), k(y_f)\in C,\qquad s\lVert g(x_\infty)\rVert\le R,\qquad \lVert g(y_\infty)\rVert\le sR.
$$
Indeed for $x\ne0$ one coordinate is invertible even after extension to $A$. Right multiplication of the column by elements of $A$ therefore parametrizes a real subspace of half the real dimension of $A^2$. Its image by $g$ serves as the excluded subspace for the second transformed column. Every rational right multiple of $x$ would give a point in that subspace.
