# Comparing inverse actions before and after moving both positions

`Move.inverse_transfer` is the leading-term step from the tame comparison in
`FacetPairedMoveStatement` to the comparison in `FacetPairedMoveAllStatement`.
It assumes a pair of rational moves that works at both pairs of positions
$(v,w)$ and $(v',w')$. The inverse actions match on leading terms at the
adjusted positions $(v',w')$ at every tame depth. The point $v'$ is tame,
and $w,w'$ are positions for the common transport of the conjugate charts.
For each inverse action, the tight entries at the original positions form a
link from $w$ to $v$. The adjustment in that direction therefore gives
$$
 (w-w')_a=(v-v')_b
$$
for every tight entry from block $a$ to block $b$. Here subscripts denote
root evaluation, with value zero for the toral block.

## Keeping one displacement at a time

Fix a depth $d$ and a rational number $q$. Project an input in the conjugate
chart to the blocks with $(w-w')_a=q$. The difference of the two position
equations shows that transport preserves this partition. Thus
`Chart.exists_directionProjection` gives a rational projected input.
By `Chart.Coordinates.leading_directionProjection` it has the corresponding
projection of the original leading term at the new position $w'$ and depth
$d-q$. The inverse move takes it to the lattice at $(v',d-q)$.

Consider the output blocks with $(v-v')_b=q$. On these blocks the old and
new cuts agree, since $d-v_b=d-q-v'_b$. The geometric inverse action after
removing the conjugator $g$ is the adjoint action of $(g^{-1}n)^{-1}$, where
$n$ denotes the geometric image of the rational move. Expand the discarded
part of the input in the axes of `FacetMoveMatrix`. Its coefficients on the
selected input blocks vanish. For any remaining input block $a$, an entry
from $a$ to a selected output block $b$ must have valuation strictly greater
than $w_a-v_b$, by the equality on tight entries. Multiplying by an input
coefficient of valuation at least $d-w_a$ gives valuation strictly greater
than $d-v_b$. The same strict bound holds for the sum (`strict_discarded`).
By the kernel of graded reduction this difference disappears on the selected
output blocks. For the toral block it suffices to compare evaluations on an
integral basis. This proves the two projection identities in `projected`.

## Comparing the two fields

Equal original input leading terms give equal projected input leading terms.
If $d-q$ is tame, apply the assumed comparison at this depth. Otherwise all
adjusted output leading terms vanish, since tameness of $v'$ places each
output cut outside the tame value group. In either case the output projection
identities give equality on the blocks with displacement $q$. These blocks
for all $q$ determine the full leading term by `weightSlice_ext`. Only the
projections and the adjusted depth vary, so the same two moves suffice for
every rational depth.
