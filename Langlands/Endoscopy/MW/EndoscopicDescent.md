# The quasi-split group of a twisted endoscopic datum

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.5, p. 9, prescribe the complex dual of the quasi-split
endoscopic group by the connected centralizer with the pinned action
obtained from the extension. This also applies to the larger extension
constructed in I.3.3, p. 60. `EndoscopicDescentStatement` gives this
realization for `Data.EndoscopicDatum`.

Let $F$ have characteristic zero and let the Weil projection to the
absolute Galois group satisfy `FiniteWeilDescent`. This is the finite
factorization property of `WeilDescentStatement`. Assume the ambient
matrix dual group is Zariski closed and has no nontrivial normal subgroup
of unipotent elements. Its classical connectedness is part of the matrix
model. For any twisted endoscopic datum $D$, the kernel of its matrix
extension is again Zariski closed and has no such normal subgroup. By
`D.dual_eq` this kernel is the identity component of the centralizer of
the twisting element.

There is a quasi-split $F$-group $H$ admitting a rational splitting over
a finite Galois subextension $K/F$ of the algebraic closure and a rational
splitting over the algebraic closure. Rationality here means that Galois
preserves the base and transports the normalized simple root maps in the
sense of `TransferFactor.IsRationalSplitting`.

For the chosen finite-stage splitting and for **every** geometric pinning
datum on $H$, `RealizesMatrixAction` supplies a closed representation of
the canonical complex dual of the based datum with image on complex points
exactly the kernel of the extension. Each $w$ has a lift $(g,w)$ in the
original extension such that conjugation by $g$ implements the pinned dual
of the star action of the image of $w$. At the finite stage one uses
restriction to $K$. These pinned lifts are asserted individually. The
continuous homomorphic section in the definition of $D$ need not act by
pinned automorphisms. The assertion concerns the group and its dual
action. The twisted space of $H$ requires additional data.
