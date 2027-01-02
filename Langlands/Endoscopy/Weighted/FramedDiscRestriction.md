# Restricting the open frame to a formal disc

Let $A$ be a coefficient algebra and let $G$ be a group on the original
power series disc. For a group $H$ on the disc with coefficients in $A$,
choose an isomorphism $d$ to the base change of $G$. Then
`FramedTorsor.discEquiv` identifies the isomorphism classes of $H$-torsors
framed on the puncture with the points of the affine Grassmannian of $G$
on $A$. Transport the group action by $d$ and retain the puncture point.
The equivalence follows from `DiscLoop.framed_eq_iff`, which detects
frame-preserving arrows, and `DiscLoop.framed_cancel`, which supplies
representatives by inverse transport. For commutative affine groups this
respects the contracted products defining both multiplications by
`Loop.Picard.mul_mk`. A further change of the original group is absorbed
into the coordinates by `discEquiv_changeGroup`, using the identity on
the underlying torsor scheme.

For a fixed group on a base, `FramedTorsor.restrictClasses_square` shows
that restriction of framed classes commutes with endomorphisms on two
tests whenever the squares of tests and of framing schemes commute. The
comparison `restrictComp` identifies both iterated restrictions with the
restriction along the common composite.

Consider now the family of a smooth separated curve over a perfect field,
with the coordinates, test algebra, parameter, centralizer, reference
pair and disc frames of `OpenFrameEquivalence`. For a chosen closed point
$x$ of the modifying set, `discOverParameter` views its disc as a test
over the coefficient scheme via the parameter on the curve. The framing
scheme `discPuncture` maps to the open complement by `punctureOpen`.
This square defines `discRestriction` on framed classes. The coordinate
change `discLabelEquiv` accounts for the two pullbacks of the centralizer,
first along the parameter and then to the disc, as well as the base
change in the Grassmannian evaluated on its own coefficient ring.

`openFrameEquivalence_disc` states that the $x$-coordinate of a class
under `openFrameEquivalence` equals `discLabelEquiv` of its
`discRestriction`. In the proof, the pulled-back frame and `discFramePoint`
agree after projection to the original torsor, hence agree by `frame_ext`.
The group comparison cancels by `discEquiv_changeGroup`. This gives
`discLabelEquiv_restriction` on representatives, and `frameLoops_apply`
identifies that class with the desired coordinate.
