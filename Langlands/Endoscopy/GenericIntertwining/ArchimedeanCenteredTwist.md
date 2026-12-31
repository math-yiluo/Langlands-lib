# Recovering the complex norm twist on an adjoint weight space

For a pinned path `Z` starting at the Levi `C` and complex character data
`d`, write $s_0$ for `Z.shift complexDegree (torusExponent P d)`. Here `P`
is the starting parabolic pair. This module derives the effect of the
coordinate identity `centeredData_recover` on the dual standard matrix and
on the adjoint character lists. It uses the complex norm $N(z)=|z|^2$.

## Two forms of the twist

`Langlands.Archimedean.ComplexBlock.twist s` keeps the integer weight of a complex
character and adds $s$ to its exponent. Its value is the old character
multiplied by $N(z)^s$. The character `PinnedPath.outerCharacter Z d β`
is the weight-zero character with exponent $s_0(β)$.

`centered_torus` evaluates the original torus element on any lattice
vector $α$. The result is the centered torus evaluation times
$N(z)^{s_0(α|_C)}$, where restriction uses the split center. The proof
expands $α$ in the coordinate axes. Additivity of restriction and of
$s_0$ turns the exponent into an integral linear combination. The power
laws apply since $N(z)$ is nonzero. The identity then follows coordinate
by coordinate.

The matrix `torusAdjoint C` is diagonal and its entry at a standard
coordinate equals the torus evaluation on the corresponding standard
weight. The identity conjugation gives `torusAdjoint_triangularAt`.
Using the entry formula on the diagonal and vanishing off it,
`centered_matrix` identifies the original matrix with `twistDiagonal`
for `outerCharacter` times the centered matrix.

## Multiplicities

`centered_blocks` takes a realization `H` of the paths, the split twist
compatibility for `C`, and unitarity of both lists of coordinate
characters. For each $β$ in the first positive set of `H.P`, the list
from `complexModelAt` for the original data is a permutation of the
centered list with `ComplexBlock.twist` applied to every entry with exponent
shift $s_0(β)$.

Indeed `complex_trace_weight` writes each character sum as a sum of torus
evaluations over the positive lines restricting to $β$. The norm power is
constant on this set, so `centered_torus` gives equality of the original
and shifted traces for every Weil element. `perm_of_complex_trace` applies
`GradedTrace.map_perm` with every degree equal to one. Equality of the
multiplicative functions recovers the integer weight on the circle and
the exponent on the radial subgroup. This proves equality of the data
used to label each character and retains all multiplicities.
