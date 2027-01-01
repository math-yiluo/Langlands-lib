# Reading the child in an ordinary pinned frame

`DescentChild.FrameStatement` concerns a given occurrence with the actual
rational twist and an inner form comparing it over the algebraic closure
with a quasi-split chart whose pinned twist is the identity. The identity
condition is on the latter chart. The rational twist need not be trivial.

The statement isolates the geometric compatibility needed in the central
case of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7, pp. 931–932. It is derived from the contracted product of
VII.1.1, p. 749, and the ordinary stable parametrization of VII.1.2–3,
p. 756. `PrenormParameters.Model` specifies the coordinate operations for
the chosen frame. `PrenormParameters.Comparison` identifies the raw pairs
and the corresponding stable quotients. Both are inputs.

For this frame there is an injection `χ` from the rational stable orbits
of semisimple points to the model parameters. Its value at a point, viewed
as quasi-semisimple, is prescribed by the ordinary prenorm map `chiOrd`
followed by `C.phi`. For every `P` using the same coordinate object and this
injection, the geometric `DescentChild.Readout P` exists. The cast makes
the identification of the given coordinates explicit. The result concerns
the actual parameters of `P` and does not replace them by a new choice in
an expansion. It imposes no condition on a particular pair or on its
centralizer or level. The outside comparisons of `DescentChild.Geometry`
are separate inputs.
