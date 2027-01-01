# Absolute normalization before choosing ordered Levi rows

`PacketTable.Orbital.Ordered.OrderedCalibrationStatement` is a derived
comparison over a nonarchimedean local field of characteristic zero.
Hiraga, *On functoriality of Zelevinski involutions*, §5, p. 1638,
(5.1), uses the freedom to normalize a Levi factor on the common
matching locus. Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.3, p. 60, use restriction of the transfer
factor. Here the comparison uses the [reduced factors](OrderedCoefficients.md)
$D_G,D_L$, which include their respective twist constants.

Fix the ambient datum $m$ and a provisional ordered Levi entry with
datum $n$. Fix a relation $R$ between their matching pairs, written
Levi first. The intended relation `Datum.Along` uses the two twisted
Levi inclusions in the source and ordinary target. It relates any two
pairs for which the ambient source point is rationally conjugate to
the included Levi source point, and the ambient target point is
geometrically conjugate to the included Levi target point. The definition
ranges over **all** such pairs. It includes a translated pair whenever
that pair lies on the Levi matching locus and satisfies these same
conjugacy conditions. It requires no extension of a singular image to a
regular row.

`calibration` uses one element $(x_0,y_0)$ of $R$ to set
$$a=D_G(y_0)/D_L(x_0).$$
It is one if $R$ is empty. Assume the root restriction of
[LeviBifactor](../SimultaneousTransfer/LeviBifactor.md) at each related
pair and its pairing restriction for every two related pairs, including
pairs in different rows. Then at every $(x,y)$ in $R$ the reduced factor
of `aligned` is $D_G(y)$ and $a=D_G(y)/D_L(x)$. In particular any choice
of the initial pair gives the same answer. With an empty relation there
is no uniqueness claim. With prescribed independent absolute factors
the relative comparison alone cannot imply $a=1$.

In the measured atlas, $m$ is already `rowDatum` from
[AubertOrderedAtlas](AubertOrderedAtlas.md). The Levi scalar is free when
setting up this auxiliary matching problem. `aligned` multiplies both
$n.A.\Delta$ and the raw scalar of $n$ by $a$, preserving its terms,
representatives, point maps, component representative and Haar maps.
The new matching predicate at $(f,k)$ equals the original one at
$(f,a^{-1}k)$, also for a general function on the ordered product.
Local solutions for the original entry give local solutions for the
aligned entry with the same central and torus measures.

`leviRows` then takes the classes, their source and product identifications
and solutions **for the aligned entry** and returns the
[measured Levi chart](AubertMeasuredLevis.md). Both restriction to common
regular rows and translation of the full rows can use this one chart.
There is no second ordered tensor correction on the Levi. This construction
does not change an existing system of class weights, force its row scale
to equal a discriminant, or assert the existence of the geometric data.
