# Integral chamber cells for the paired products

`PairedCut.BranchTables.partition` strengthens the existence of the products
in `PairedMeasuredProduct`. Keep the finite common action, the two Levi sets,
the first Levi directions and invariant frame, and a pair of stable families
with normalized induced rows. Assume the residue characteristic divides
neither Weyl group order nor the common group order. For the supplied branch
tables of a transverse section and any two retained regular parameters,
assume the local face model statements for both families. Then there are
`ProductRows` realizing the positive table and the product of the auxiliary
tables, with integral heights and finite chamber cells for every whole row
on either side.

The finiteness here is a partition in each class into finitely many
measurable cells covering the support of the density. Each cell has finite
measure, a sample point, constant density and constant differences between
parabolic heights. Integrality means that each height lies in the image of
the integral cocharacter lattice by the corresponding height vector map.
These two properties permit counting lattice translates of a truncated
face using only the sample points.

## Auxiliary factors

`InducedDatum.CellModel` retains the partition and the integrality proof
together with measurable differences and all face values of a block. For
a unit table use one point of the prescribed mass with zero heights. For a
transverse evaluation choose the normalized local family for the induced
datum along the decomposition map. Its Levi roots have unit values, hence
its mass is one by `mass_one_of_levi_units`. The transverse moment theorem
computes the root moment where the distinguished root occurs. Projecting
the local block with the place degree gives the segment values, including
the degenerate case on a row missing that root.

The same projection takes the finite partition by integral double cosets
to `LocalLieFamily.globalCells` and preserves integrality by
`integralHeights_globalBlock`. This step uses the actual projected block,
since its face values alone would give no partition. Products take Cartesian
products of cells and add heights. `product_nodeAt` gives the face entries
of the convolution. `Table.CellModels.products` follows the bracketing of
`productList`, using the unit point for the empty list. This applies to the
split place and each exceptional place by `AtEvaluation.cellModels` and
the tameness of the corresponding group.

## Retained factor

For each admitted row, `StableLieFamily.positive_partition` takes the
positive model with its specified coefficient. Its local cells and integral
heights combine with those of the auxiliary block. `positiveTable_face`
uses the local face model statement to give every retained face entry.
Performing this construction with the first frame and its transport to the
second side gives the two partitions in the assertion. A geometric count
of the residual masses in these cells is a further input to the trace
comparison.
