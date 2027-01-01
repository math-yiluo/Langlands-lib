# Changing depth along a plane

At a point on a model plane, `along` selects a simple Levi label if its
parahoric induction is selected. The functor takes isomorphisms to
isomorphisms, so this defines a selection on classes.

Suppose $x$ lies in the closure of the old cell of $y$ and $s<b$.
For a [lowered model](Planes.md) with $x$ on its plane and $y$ on the
old one, `Lower.induced_iff` compares the induced classes from any simple
new Levi label and any simple old constituent of its restriction. By
[`Lower.appears`](LeviChange.md) the induced old class occurs in the
restricted new class. Now [`incident_iff`](ReadSystem.md) identifies the
old selection test with the incident selection test. Taking one
constituent gives `Lower.along_up`, equality of the incident selection on
labels and the old one raised by `Sel.up` along the Levi inclusion.

## Propagation of the purified classes

Assume [pure propagation](Propagation.md) and `PlaneFacts`. Fix a positive
grade $n$. In `PurePropagation.across`, start with a new label whose
induced class passes the incident test for an old cell of grade $n$.
The comparison yields an old selected induced class, so `on_plane`
propagates the old label throughout that plane. At each point, `through`
gives an incident cell of the same grade on the plane, with an offer
having the same radicals. `Lower.enters` then selects the new induction
there for the [purified selection](Criterion.md).

For `pureAt_family`, a surviving class comes with an old cell and a
purity witness. Lower its model, use `pureAlong_iff` to get a simple
inducing label, then apply `across`. The lowered model contains an offered
subflat for the refined cell at $x$. Restrict the resulting family using
[`family_subflat`](Labels.md). The resulting label is common to the entire
subflat. The original choice of old cell and plane may depend on the class.

## Support

`support_pureAt` proves equality with `oldStar` at every positive grade.
One inclusion holds by `support_pureAt_le`. Conversely, start from a
selected class on an old cell of grade $n$, take its propagating label,
and lower the plane. It contains the whole old closure. For each point of
that closure [lift the label](LiftLabel.md) and use `Lower.enters` with
the original old cell. This constructs a selected class there. The equality
concerns existence of classes, with no claim that all such classes occur
in a given smooth representation.
