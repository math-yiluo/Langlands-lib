# The original centralizer point in pinned coordinates

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
p. 142 and §5.2, p. 148, uses the centralizer at the original element
and the parabolic obtained by intersection. `PinnedLevi.Base` identifies
the element of the diagram with a point of the ambient compact chart.
Its two equalities specify both the geometric point and its algebraic
adjoint action on the Levi.

* The diagram unit condition gives a rational integral Levi coordinate
  $x$. On geometric points the action of its translate is the original
  action followed by conjugation by $x$. `adjoint_base` uses the
  compatibility at the corrected origin and smoothness in characteristic
  zero to deduce the equality of algebraic automorphisms.
* `Target.finite_base` translates the chosen rational Levi origin by $x$.
  The coordinate comparison identifies the geometric image with the
  diagram base, which is torsion. The finite order implication of
  `DiagramLeviRealizationStatement`, under `WaldspurgerGroupBound`, gives
  prime-to-residue-characteristic torsion in the ambient chart. The
  inclusions of the rational Levi and its twisted space identify the
  translated point there.
* `Target.exists_base` pulls the realization back along the ambient chart
  and takes a smooth connected fixed group for the translated action.
  `Base.direction` chooses an original direction by applying
  `DiagramOriginalDirection.exists_direction` with the model and action
  equalities. This construction precedes the selection of a matching row.
