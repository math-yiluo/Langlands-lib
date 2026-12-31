# Freeness at the unit modification

The multiplicativity argument for framed loop gluing in `FramedLoopClasses`
needs one point at which the loop action has an injective orbit map. For
Springer fibres we obtain this point from the identity modification
under the following hypotheses.

For a Springer datum $D$ over the disc, take $G$ flat and locally of
finite presentation. Then `unitModification` is the identity modification
with membership in the fibre via the tautological section. For
`unitModification_free` assume also that $G$ is affine, $J$ is smooth,
affine and commutative, and the field space of $D$ is separated over
the disc. Assume that the centralizer homomorphism $θ:J→G$
fixes the section, extends to the required action, and identifies $J$ with
its stabilizer on all tests. If two classes have the same translate of the
unit, choose framed representatives. By `Picard.act_unit_iff` they give two
reductions of the resulting modification along $θ$. The first reduction
gives a reference frame locally on its torsor, using separatedness to
extend the frame equation. Smoothness of $J$ enters through the frame
torsor theorem, which gives uniqueness up to framed isomorphism, hence
equality of the classes.

In `DiscLoop.fixedCentralizer_stabilizer` the original field of the disc
section takes values in an open on which the evaluation has the regular
stabilizer property. This range condition persists after passage to each
disc test. Transport the stabilizing equation to the original field by
equivariance, apply the regular stabilizer property there, and lift the
result back by the base change equivalences. Injectivity follows from the
same equivalences and injectivity of regular evaluation. This proves the
stabilizer hypothesis used by `sectionAction_free`. The stabilizer
calculation itself does not require smoothness.

For both `sectionAction_free` and `exists_free_loop`, take $J$ smooth,
affine and commutative over the parameter space and $G$ affine, flat and
locally of finite presentation over the curve. The invariant map $χ$ is
assumed affine, which makes the pulled-back field space separated.

`DiscProduct.DiscReferencesRegular` requires the range condition for all
chosen disc reference sections. Under the preceding assumptions, this condition and regularity of
evaluation on that open suffice for `exists_free_loop`. It takes the product of the
points from `sectionAction_free` and proves injectivity componentwise.
The conclusion concerns the orbit at this point only.
