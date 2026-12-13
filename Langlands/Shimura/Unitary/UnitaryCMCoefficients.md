# Quadratic coefficients of a unitary chart

`cmCoordinates` constructs the local quadratic data needed to compare the
unitary chart with its similitude group. This is a specialization of the
subgroup comparison in Clozel (1990), §6.1, pp. 282–285 to a CM extension
$K/E$ at a rational prime unramified in $K$.

The equivalence `cmLabel` groups the places of $K$ by the place $v$ of $E$
below them. Conjugation preserves this grouping. The chart datum restricts
to the product over each fibre, with its original Hermitian matrix and
valuation rings. At a fixed place the unramified quadratic condition follows
from that of the original chart after identifying the two index casts.

The algebra $M_v=\prod_{w\mid v}K_w$ has dimension two over $E_v$ by the
sum of the local degrees. The completion maps preserve normalized valuations
because each relative ramification index divides the absolute index one.
They give a continuous scalar map, which is a closed embedding by linearity
and completeness. Completed conjugation commutes with the scalar maps, and
acts nontrivially on the diagonal copy of $K$. Its fixed space is therefore
a proper subspace of a two-dimensional space containing the scalar line,
so it equals that line. This proves the cyclic algebra condition for both
split and inert places.
