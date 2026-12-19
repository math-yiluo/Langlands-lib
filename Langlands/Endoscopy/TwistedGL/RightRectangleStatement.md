# Descent and the right rectangle

`RightRectangleStatement` isolates the functoriality and image argument
in AGIKMS, Theorem 3.4.2, pp. 72–73. The two lists of inducing data are
written in the same block shapes, after identifying the permuted twisted
shapes with the original ones. Each row has the same weakly decreasing
real exponents on both sides. Its two lists of irreducible admissible
tempered representations are related by given block equivalences. The
row reversals have regular normalized presentations at the row exponents.

In the notation of the paper the primed data represent the column of
\(w(\tau_1\circ\theta)\), and the unprimed data the column of \(\tau_1\).
The assertion allows any `BlockEquivalences` on the corresponding slots.
Choosing these equivalences by Whittaker normalization and identifying the
twisted blocks are separate issues. The point of the assertion is that
one choice fixes all three horizontal arrows.

* `firstEquivalences` lists the row maps in the first order and
  `reorderedEquivalences` reads those same maps in the second order.
  `induceBlocks` twists by the specified parameters and induces their
  tensor product. This gives \(\Phi_1\) and \(\Phi_2\).
* `DescendsOnRows` requires the map on each image to take a row quotient
  vector to the quotient of its image by the induced block map. Here
  `yEquiv` identifies the real and complex models of each inducing row.
  The statement gives existence and uniqueness of these image equivalences.
  Inducing them at zero outer shift gives \(\Phi\).
* Given a normalized reordering value \(A\) on the unprimed list, there is
  a unique such value \(A'\) on the primed list. For the two `rowQuotient`
  maps \(q,q'\), `RightRectangle` asserts bijectivity of the three horizontal
  maps and the equations on sections
  \[
  A\Phi_2=\Phi_1 A',\qquad q\Phi_1=\Phi q',\qquad
  qA\Phi_2=\Phi q'A'.
  \]
  The vertical composites are precisely the two `langlandsProjection` maps.

The generality comes from naturality of the normalized operator under
changes of realization of the factors. On each row this gives an
isomorphism on the images of the reversal operators. The lower square on
the full group uses induction in stages, whose evaluation at the identity
of the inner Levi is the identification on p. 73. The upper square uses
the same naturality for reordering.
