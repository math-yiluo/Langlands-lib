# Restricting the field models and assigned Aubert family

In the co-tempered assignment of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§5.1 and 5.4 (pp. 97–103), interchanging
the two special linear factors preserves the group index. Thus the
parameter and the tempered source have the same standard degree. This
allows the [degree restriction](StarBounded.md) used for the Jacquet
table to be applied on both sides at once.

`StarBounded.family` keeps the infinitesimal classes, duality, swaps,
component identifications and weight strings of an Aubert family at its
original degree bound. The field models, common field data, packet
coordinates, bases and Weil labeling have corresponding restrictions
with unchanged representatives and names.

`StarBoundedFamilyStatement` asserts three equivalences between the
restricted and original families. The comparison of the assigned packet
with the Aubert construction, the sign relation `AubertFamily.Star` at
the Arthur element, and the virtual character relation on supported tests
are each preserved and reflected. The sign relation here is the one used
in §5, separate from the scalar equation in §7.
