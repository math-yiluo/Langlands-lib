# Measuring the added coordinate of a transfer image

Arthur's stable trace formula I, §8, (8.1), pp. 104–105, uses a transfer
factor for the unramified coordinates. This module derives a criterion for
`MeasuredTransfer` in `MeasuredTransferRows` when the Levi datum comes from
a proper endoscopic class. It concerns a single enlargement of the set of
places from $V$ to $W$.

`Measures` fixes an inclusion of the finite Hecke space at $W \setminus V$
in the tests of the product, with a measured class for each orbital on this
subspace. The independence theorem for measured classes gives
`Measures.independent` using the original case in the raw family and
conjugacy of the measures. Given an equality between the transfer row and
the model vector transported by a class bijection, `Measures.of_row`
uses all the finite Hecke tests. The transfer law expands as a finite sum.
Expressing it as a linear combination and reindexing along the embedding
gives the required equality of distributions.

`MeasuresImage x l e` requires such a measurement for the added coordinate
of **every** decomposition $x = \mathrm{some}(y \otimes k)$, with fixed
model element $l$ and class bijection $e$. It makes no assertion of
existence of a decomposition. For a proper class,
`RealizedTransfer.Level.AddedRow.of_pairs` proves the added row identity
on the span by linearity from its values on inserted locally matched pairs.

`Realizes.measured_image` assumes a realized pair, local transfer,
surjectivity on source labels, both product row laws, the target Hecke
inclusion, the dimension and principal hypotheses with toral images at both
levels, coverage on both sides and the target stable tensor law. It takes a
unipotent target label and the model row identity at its projected stable
coordinate. In each decomposition of its image, `image_product_iff` gives a
second added row on the same matching space. Independence from `Measures`
allows `AddedRow.unique` to identify the two rows. Applying `Measures.of_row`
then gives the measurement. The orbital measurements, the bijection and the
model identity on matching tests remain inputs.
