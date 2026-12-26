# Whittaker dimension on every connected constituent

`TableLinesStatement` is the multiplicity bound needed alongside the generic member property in the application of AGIKMS, Appendix D, pp. 180–182. Lemma 2.1.1(b), p. 34, motivates keeping both constituents when an even orthogonal restriction splits. The assertion here is derived for the smooth local packet models.

A classical chart realizes the connected packet. Every table occurrence has the representation label of some full occurrence of that chart. The subgroup and character agree with the chosen Whittaker datum via the chart, and in even orthogonal type the chart involution preserves its connected conjugacy class. Assume `Generic.UnitMultiplicity` on the connected packet. This includes the assertion that any nonzero Whittaker form on each member spans its space of forms.

The conclusion holds for every irreducible embedding into a full restriction. Its space of forms for the restricted subgroup and character is zero or one-dimensional. This supplies the bound in `TablePlace.SignedSource.ConnectedLines` even when the particular embedded representation was not chosen as a connected packet member. It leaves open how many constituents of one restriction have a nonzero form.
