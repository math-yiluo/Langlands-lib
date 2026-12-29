# Ordinary image fibres at a common regular parameter

`OrdinaryContext.IsRowFibre C D y Y` records two facts about a toral
coordinate vector \(Y\) for the endoscopic group. The row \(y\) lies in
the stable toral class of \(Y\). For each stable conjugate \(z\) of \(y\),
the set of all \(x\) with `D.image z x` is the stable toral class of the
ambient coordinates of \(Y\).

This description is derived from the geometry of ordinary diagrams.
Work over a nonarchimedean local field of characteristic zero with a
chosen algebraic closure, with identical ambient and quasi-split groups,
identity twist on points, pinned dual groups and `OrdinaryGeometry C D`.
On a row of `C.Rows`, `OrdinaryGeometry.image_iff_mem_toralTargets`
first removes the twist by `OrdinaryGeometry.image_iff`. A direct image
belongs to the toral target set by `ImageAt.mem_toralTargets`. Conversely
`nonempty_imageAt_of_mem_toralTargets` constructs a direct image by
descending a geometric torus isomorphism.

Given `RealizesPointed` on an unramified quotient, `row_fibre` applies
`RealizesPointed.row` to a row of `D.rows`. It obtains \(Y\), regular
both endoscopically and in the ambient group, and a regular parameter
represented by the transported ambient vector modulo the endoscopic
Weyl group. The row belongs to its own stable class by the identity
element. The lemma `row_stable` allows the image criterion to be
applied to every member of this class, yielding `IsRowFibre`.

`IsRowFibre.at_bases` uses `StableToralClassProof.mem_iff_conjugate`
to express both assertions in terms of stable conjugacy to arbitrary
rational base points in the respective toral classes. This step requires
membership of the base points. It makes no assertion about transfer
factors or the choice of integral models.
