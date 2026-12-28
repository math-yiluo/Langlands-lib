# Stable labels at a fixed position

Arthur, *A stable trace formula I. General expansions*, §7, (7.3)–(7.4)
and §10, pp. 139–140, uses the stable labels of the groups supplying the
transfer. This module identifies the labels that index the potential
summands at one position in the two enumerations. There is no condition
on the value of the stable coefficient.

For an enlargement with a specified part and a fixed choice of datum,
`labelSet` keeps stable labels on a quasi-split source that are elliptic
and admissible and whose transfer image satisfies `Splits`.
This means that the image equals the product of an original
and an added label and that this product has the prescribed part.
Different stable labels can have the same image.

For a unipotent part and toral images of the proper transfers,
`mem_labelSet` removes the admissibility condition. The transfer preserves
the identity part by the comparison on a common torus, so the source label
is admissible. With the distinguished datum, `mem_labelSet_none` requires
only the unipotent part hypothesis. The image is the label itself, so the
test for splitting reduces to its part and membership in the product range.

`fromLabel` chooses factors witnessing splitting and recovers a parameter.
The recovered stable label determines the input. Conversely, every
parameter over the given datum has such factors and parameter extensionality
identifies it with the reconstruction. `fibreEquiv` applies this bijection
at a fixed Levi and datum. Setting the datum to `none` gives the residual
version. `flagFibreEquiv` uses the latter separately on each auxiliary
group and on the distinguished group, keeping the ambient quasi-split
condition in the distinguished branch. The label identities show that
these equivalences preserve the full stable label including its source
case. They do not require toral images.
