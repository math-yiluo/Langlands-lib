# Localization of global component signs

Arthur §1.4, pp. 39–40, especially (1.4.16), and Mok §2.4, pp. 30–31, obtain the map of component groups by restriction of a parameter and inclusion of centralizers. Here we compute the resulting map in the sign presentations of [global blocks](Blocks.md) and [local occurrences](../Packet/Occurrence.md). See also AGIKMS §1.5, pp. 20–21 for the common quotient and its relation to connected groups.

## Input to the calculation

Let $I$ index the distinct global blocks of a discrete parameter. At a place, decompose the localization of **each** block into irreducible summands. Retain the good summands, those of the required self-dual or conjugate-self-dual type, with every occurrence. A `Localization s κ` supplies their [family](../Packet/Occurrence.md) on $J=$ `κ` and the function $p:J\to I$ recording each parent. In particular the local isomorphism relation must be taken **across** the different parents too. The calculation is conditional on this occurrence data. It does not find the local GL parameters, their decompositions, or the centralizer identifications. At a split unitary place take $J$ empty, since the GL centralizer is connected.

## On sign vectors and their quotients

A scalar sign on a parent acts on each of its local constituents by the same scalar. Thus `replicate` is the linear map $x\mapsto x\circ p$ over $\mathbf F_2$. The global isomorphism relations are zero since each global block occurs once. The all-ones vector goes to the local all-ones vector. These two checks give `respects` and `central`, so `full` descends to the quotients by isomorphism and central relations. In particular `full_gen` computes

$$e_i\longmapsto\sum_{p(j)=i} e_j$$

in the **quotient**. It expands the indicator of the fiber as a sum of coordinate vectors. Repeated isomorphic constituents can therefore cancel. No choice of a single representative of a local isomorphism class suffices for the sum. Under a reindexing carrying old isomorphisms to new ones, `reindex` supplies the hypotheses for [projection](../Packet/ComponentProjection.md). Provided the parents agree, `project_full` proves the triangle commutes by evaluating on representatives. This even works for a subset when the projection respects relations.

## Determinants

For a nonsplit decomposition where the other summands occur in pairs of equal dimension inside each parent, `PairedRemainder` records the consequence

$$N_i=\sum_{p(j)=i} N'_j + 2 b_i,\qquad b_i\in\mathbf N.$$

This includes paired non-self-dual constituents and even multiplicity of the opposite type. The hypothesis alone is only numerical. `determinant` groups the local determinant sum by $p$ and reduces these equalities modulo two. Thus the determinant kernels map to each other, and even total degree at the source gives zero determinant of the local central sign. Applying the same relation checks on the kernels gives `sp` and `even` on the symplectic and connected even orthogonal presentations. The squares with `spMap` and `evenMap` commute on representatives, hence on their quotients. The symplectic use is in odd standard dimension. The full even orthogonal quotient uses `full`.

`diagonal`, `diagonalSp` and `diagonalEven` collect the maps in a dependent product over any type of places. There is no finite support condition on a diagonal image. Finiteness enters in pairing it with a family of characters trivial at almost all places.
