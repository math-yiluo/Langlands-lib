# Loops over a finite product of coefficient algebras

Let $A$ and $B$ be commutative algebras over $K$, with an isomorphism $e:A\simeq B^I$ of $K$-algebras. The indexing type is small, as for the branches of a closed point. Let $G$ be an affine group scheme on the disc over $K$.

`positiveEquiv` identifies positive loop points over $A$ with $I$-tuples of positive loop points over $B$. For finite $I$, `loopEquiv` gives the same identification on loops. In both cases the $i$-th coordinate map is extension along the projection of $e$ to $i$. The square with restriction from the disc to the puncture commutes by naturality. Consequently a loop belongs to the integral image if and only if every branch does. For the reverse direction, choose preimages branch by branch and assemble them by the positive loop equivalence.

Here is the construction of the isomorphisms. First, `points` shows that when a family of algebra maps identifies the source algebra with a product, the induced map on affine points is bijective. Evaluation on the coordinate ring detects equality. Given a tuple of points, take the product of their evaluations and compose with the inverse algebra isomorphism to obtain a single point.

Apply this argument to the two coefficient algebras of series, using the given projections on every coefficient. In both cases injectivity follows coefficient by coefficient, and the inverse combines coefficients by $e^{-1}$. For Laurent series the resulting support lies in the union of the component supports. This is a finite union of partially well-ordered subsets of the integers, so it too is partially well-ordered. This is where the finite branch condition enters.
