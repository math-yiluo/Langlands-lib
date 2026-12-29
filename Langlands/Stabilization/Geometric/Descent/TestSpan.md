# Detecting the semisimple block on matching tests

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 15–16, uses the full space of unipotent distributions in Jordan
decomposition. For the invariant basis of *A stable trace formula I.
General expansions*, §1, pp. 15–19, the following linear algebra
criterion tests equality with the ambient block. It requires no
finiteness of either basis.

`TestSpan` concerns pairs of tests whose ordinary regular germs agree.
For each ambient coordinate in the specified part and semisimple class,
there must be a finite list of descendant unipotent coordinates such
that vanishing on the list forces vanishing of the ambient coordinate.
The reverse condition uses a finite list of ambient coordinates for
each unipotent one. In each case the list works for all matching pairs.

`mem_span_iff_finite_tests` shows that a linear functional belongs to
the algebraic span of a family exactly when it vanishes on the common
kernel of some finite subfamily. The proof uses span induction in one
direction. In the converse direction the span of the finite subfamily
equals the annihilator of its common kernel by finite-dimensional
duality. Using the common kernel of the entire family in this argument
would require further justification for an infinite family.

Given ordinary germ transport, `GermTransport.testSpan_iff` applies
this criterion in both directions. Every ambient test has a descendant
test with matching germ, and each transported form evaluates there
as its unipotent coordinate. Thus `TestSpan` is equivalent to equality
of the span of all transported forms with the ambient block space.
The existence of matching tests and the dependence of the unipotent
forms on the regular germ are inputs to the transport.
