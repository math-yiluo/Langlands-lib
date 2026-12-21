# Rational conjugacy of extended pinned representatives

Let \(C\) be an integral local Levi datum over \(F\) and let \(K/F\)
be an algebraic extension of nonarchimedean local fields with compatible
valuation ring maps. Write \(E,L\) for the separable closures of \(F,K\).
Use a compatible field square with \(L/E\) algebraic and splitting
quotients compatible under restriction as in `LocalLevi.scalarExtension`.
Write \(C'\) for that extension of \(C\).

`LocalLieFamily.scalar_pinned_conjugate` applies to local Lie families
\(U,U'\) for \(C,C'\) whose integer scales agree under the simple root
equivalence. Suppose regular parameters \(b,b'\) have toral representatives
\(X,X'\) with \(X'(\chi)\) the image of \(X(\chi)\) in \(L\) for every
character \(\chi\). There exists a point \(n\) of the upper Levi over
\(K\) such that
\[
  \operatorname{Ad}(n)\bigl(\operatorname{leviLie}(U.y(b))\bigr)
  = U'.y(b').
\]
Here the comparison of Levi groups uses the identity identification of
the upper Levi with the pullback of the original one.

The proof first identifies the geometric image of a rational vector.
Applying both pullback equivalences to the Lie map of the pinned cell
removes the tower isomorphism by `ScalarPinning.kernel_groupIso`.
The remaining operation on a tangent over \(E\) is just the coefficient
map \(E\to L\), by naturality of the pullback comparison. For a tangent
over \(F\) this gives the same result as direct extension to \(L\).
On the other side the identity differential and the pullback
equivalence leave the coefficient map through \(K\), which also equals
direct extension to \(L\). Injectivity of both equivalences proves
`ScalarPinning.cellMap_rational`.

`ScalarPinning.CellMatch` records two compatibility conditions for a
map of pinned cells. Its Cartan condition compares vectors with matching
parameter values. Its rational condition compares the two geometric
images of each rational Lie vector, allowing an identification of the
upper group with the pullback. `ScalarPinning.matches_extend` combines
`ScalarPinning.cellMap_cartan` and `ScalarPinning.cellMap_rational`
to verify these conditions for the same map, with the prescribed bijection
of simple roots. The proof specializes them to \(C'\) and applies
`LeviExtension.pinned_conjugate`. In this last step the common scales
identify the lowering terms, and rationality of the conjugating point
comes from the pinned cell criterion.
