# Geometric points of the residual product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.15.1
and its proof on pp. 85–86, compare the diagonal quotient with the Hitchin
fibre. This module gives the point and arrow data of `QuotientPoints` for
the residual stack using the loop coordinates of `DiscLoopProduct`.

Work on the smooth separated relative curve of dimension one over a
perfect field, with the parameter over an algebraically closed extension
$\Omega$. Use the coordinate discs at finitely many closed points, the
reference pair with its disc sections, the gerbe presentation on the
specified open containing the inverse image of the regular semisimple
locus, the condition on the parameter off the discs and the puncture
sections of `loopPresentation`. The residual acting group must be flat and
locally of finite presentation. The additional inputs at $\Omega$ are

* `LoopQuotient` giving equivariant surjections on the local factors with
  kernel acting freely and transitively on each fibre of the space map,
* `FrameModel` presenting the global Picard torsors by framed points,
* for each local translator $l$, an isomorphism up to existence between
  the torsor underlying the residual gluing of its projection and the
  original `loopGlue` of $l$.

`LoopQuotient.quotientPoints` sends $(x,Q)$ to the quotient point of the
reduction of $x$ and a chosen lift of $Q$. For fixed local translator,
`residualArrows` uses `FrameModel.comparison` to identify the global
isomorphism with a frame change. Then `quotientArrows` gives precisely the
arrows between the two quotient objects. To cover an arbitrary object,
`point_cover` first gives a local point and a frame. Lift the local point
through the surjection and replace the frame using `liftPointIso`.

This computes the arrow sets and gives representatives up to isomorphism.
It does not construct a morphism of stacks or prove that a particular
morphism acts via these bijections.
