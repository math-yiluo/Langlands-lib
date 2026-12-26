# The diagonal groupoid in Springer and Picard coordinates

This is a calculation of the groupoid of points in the product construction
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85,
using the local factors of §§3.2–3.3. It combines `DiscLoopFactors` and
`DiscLoopArrows` with the gluing and twisting calculations in `DiscQuotient`.

Work over a perfect field on a smooth separated curve, with a test algebra,
finitely many closed marks with coordinates, a characteristic parameter,
a reference pair in its fibre and a choice of integral frames of its bundle
at the marks. The acting group and the commutative group in the stabilizer
evaluation are affine, flat and locally of finite presentation over their
respective bases. The invariant map is affine. Assume the evaluation gives
a gerbe presentation on the chosen open in the field space and that this
open contains the inverse image of an open in the characteristic space
containing the parameter on the complement of the marks.

The objects are pairs $(x,B)$ of a tuple of Springer points and a global
centralizer torsor. The functor `loopProductMap` first uses the inverse of
`loopSpringerEquivalence` to recover modifications, then glues and twists.
`byLabels` equips the pairs with an auxiliary induced category so the
functor uses the same morphism universe as `productMap`.

The arrows of `loopDiagonal` from $(x,B)$ to $(y,B')$ are precisely pairs

$$z\in\mathrm{LoopPicard},\quad z\cdot x=y,\qquad
  i:\mathrm{loopGlue}(z)\xrightarrow{\sim}(B')^{-1}\otimes B.$$

Here `loopGlue` uses the inverse Picard comparison and glues the resulting
modifications. `gerbe_loopSmul` verifies the hypothesis on the label action
in `discreteArrowsEquiv`. Composing with `localArrowsEquiv` gives the
bijection `loopArrowsEquiv` with arrows in the Higgs fibre. Identities and
composition are transported through this bijection. By tensor cancellation,
`loop_orbits_iff` says that the same $z$ must satisfy $z\cdot x=y$ and
$B'\otimes\mathrm{loopGlue}(z)\simeq B$.

If `PunctureSections` holds, `loopPresentation` gives the resulting
`ProductPresentation`. Its essential surjectivity follows from the one
for `productMap` and the unit of the Springer equivalence. Hence its
`equivalence` and `classes` identify the presented groupoid and its orbits
with the fibre and its isomorphism classes. These assertions concern the
fixed test algebra under the stated hypotheses. They do not show that a
quotient stack is representable or that a morphism is a universal homeomorphism.
