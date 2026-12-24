# Both co-tempered conclusions on one packet table

This is a conditional application of the character and scalar reductions
for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations
and co-tempered A-packets*, arXiv:2410.13504v3, Theorem 1.10.5, p. 33,
and Theorem 5.4.1, pp. 102–103. The target is `CoStage` for the component
claims of the row system. The character calculation and the scalar argument
refer to the same operators, packets and Aubert family.

## Where the packet prescription is needed

For an Aubert family through degree $N$, `AssignedOutside` requires the
prescription at co-tempered keys of degree at most $N$ which are not
tempered. This includes smaller degrees. It allows an equivalence of
occurrence sets preserving labels and pairings. `installed_outside` proves
it for the [installed family](LocalAubertInstallation.md), since the
exchanged input packet is unchanged and the new entry is the prescribed
packet. More generally `assignedOutside_iff` characterizes it by matching
the extended and original packets at every key. At tempered keys and
outside the range the extension leaves the packet unchanged.

`characters_on_table` uses [stage geometry](LocalAubertGeometry.md) on
the original system, the principal and ordered reductions, component
tempered input and reference tests. The [overlap comparison](ComponentAubert.md)
gives assignment at the remaining keys. `assigned_of_overlap` joins the
two prescriptions. For each target parameter the geometry now proves
`GeometricData.Conclusion`, including the prescribed pairing, both
normalizations of the character relations, multiplicity one and the two
pointwise virtual transfer identities. The geometric family at every such
parameter equals the given family for that extension.

## Scalar input and simultaneous application

`CoTowers` assumes, once assignment is known, compatibility of each
co-tempered target with every presentation, and towers for every realization
and splitting. The one-block stages use `DiagramStages` for the same family.
`scalar_of_towers` applies the [component scalar reduction](../CoTempered/ComponentScalarReduction.md)
with these inputs, tempered pairing bijections and the two packet hypotheses.

`coStage_on_table` makes the scalar implication explicit. It supplies that
implication with assignment from `characters_on_table` and joins the result
to the character and multiplicity conclusions. `coStage_of_letters` uses
`Below` and `ComponentEarly` to obtain the two packet hypotheses, generator
tests and support spans to obtain the reference tests, and `scalar_of_towers`
for the implication. The conclusion concerns the original row system. The
transfer and scalar reductions, geometric and tower data, assignment outside
the overlap, pairing bijections and test hypotheses are inputs. This does
not deduce Theorem 1.10.5 from Hypothesis 1.10.4 alone.
