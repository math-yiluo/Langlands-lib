# Springer sections from Higgs fields on a disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, pp. 41–42
and §4.15.1, pp. 84–86, motivates comparing a local modification of a
Higgs pair with a point of an affine Springer fibre. This module derives
that comparison in given loop coordinates.

Fix `c : DiscLoop.Coordinates E P i θ` and local Springer data `D` for
the target group of `θ`. The additional data `c.Fields D` consist of a
map of field spaces over the disc, equivariant after changing the group
by `c.d`, carrying the open reference field evaluated at `c.p` on the
puncture to the pullback of `D.gamma`. Only this direction of the map
is required.

For a disc modification `M`, `sectionMap` composes its field with the
map of field spaces. The action after change of group uses the inverse
of `c.d`, so the two equivariance identities give a section map for
`c.pair M`. Given an arrow from `M` to the direct modification of a
Higgs pair `Q` with open frame `f`, `pairPoint_field` computes the value
of the field at the punctured frame. The reference condition therefore
makes the map a Springer section (`sections`). Applying
`SpringerDatum.mem_fibre_iff` gives `springerPoint` with underlying
Grassmannian class represented by `c.pair M`.

Now let `w` compare the input and output modifications with a twist,
with affine structure maps for the original groups. Assume the frame
identity `PunctureFormula w v`, flatness of the local twisting group,
separatedness of the local field space and `D.Fixes θ`. The descended
section `twistSection` equals the section computed from the output Higgs
field by `SpringerDatum.sectionUniqueness`. For `springer_smul` also
assume the two local groups affine, the twisting group commutative and
locally of finite presentation, `TwistedTorsorStatement` and
`D.Extends θ`. The Picard class of `c.picard v L` sends the input
Springer point to the output Springer point. Equality of the underlying
classes follows from `Coordinates.springer_val`, and subtype
extensionality lifts this equality to the fibre. These calculations
leave the choice and existence of coordinates explicit.
