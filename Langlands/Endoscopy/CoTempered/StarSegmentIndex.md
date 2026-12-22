# Segment labels on the inducing parameter

In the three derivative cases in §§7.4–7.6 of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
the chosen Weil class must also be available as a supercuspidal label in
the standard modules. `StarSegmentIndexStatement` is an internal comparison
of those two indexing sets.

`StarPlace.UnitaryClass` selects classes represented by the irreducible
Weil restrictions of tempered parameters with trivial Deligne action.
`StarSegmentData.Indexed` assumes an equivalence from the segment labels
onto these classes, identifying each label by the constituent multiset
of its Weil representation. This is an explicit parametrization hypothesis.

Under this hypothesis the constituent map is injective. For any packet
case in the domain of the common field and any compatible row labels,
the map `Z.Z.f` to the labels of the packet case is injective. Its image
contains every class occurring in the inducing parameter. Consequently
each derivative chain determines a unique segment label. The conclusion
requires no coverage of classes outside that parameter.
