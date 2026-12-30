# Normalized matching on the fixed component table

This is an internal application of the character argument in Atobe–Gan–Ichino–
Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Theorem 5.4.1 (pp. 102–103),
to the ordered choices of §1.6 and Remark 1.6.1 (pp. 21–22). The local
system, its transfer table and its packets are held fixed throughout.

## Geometric and tempered inputs

`ComponentTwists` uses one atlas whose installed table is the specified
transfer table. For each co-tempered target it requires chart coverage for
every ordered choice on the template. Its geometric witness uses exactly
the given Aubert family. `OrderedSystems` asks that each further choice at
the target occur in a system of choices with compatible ordered cuts.
This allows the Weil characters in a cut to constrain choices at other
keys as well. At the exchanged tempered parameter `ChangedCharts` asks for
an ordered normalized identity only where that system changes the original
choice. The chart lies over the lowered choice and belongs to the same
atlas. These data, including chart coverage, are hypotheses.

`Atlas.changes` uses `Charts.ord_iff` at the lifted entry. This converts
matching of the two connected factor tests against the supported full test
into normalized matching for that chart. Lowering and lifting recover the
given choice. `rows_of_systems` obtains the unchanged tempered identities
from `componentThrough` and `localIndex` with the geometric endpoint, then
combines them with the changed identities. It applies ordered descent for
each system and retains the result at the specified representative. This
proves row ECR2 after selecting any one choice. The selected table itself
need not satisfy the simultaneous cut conditions.

## Joint output

`component_orbital` uses `characters_on_table` with principal reduction,
stage geometry, assignment outside the tempered overlap, component tempered
input and reference tests. It obtains a single assignment and both character
relations in row and point conventions, together with the prescription,
multiplicity freedom and the two virtual transfers in `Conclusion`.
`Atlas.prescribed` combines the principal row with the selected ordered
rows. For every choice, `ComponentOrbital` gives a chart with both matching
comparisons, both normalized identities and a bijection on supported tests.
It also retains `TrivialEndpoint` for the degree-zero orthogonal group and
the conversion of connected tests. Closure at the selected choice and the
star and virtual sign formulas give `OrderedPackets`, including both twisted
side packets and the ordered virtual product on the same normalized matches.

`component_orbital_of_letters` uses the lower degrees and early component
step with tempered generator tests and overlap spans to supply the tempered
input and reference tests. The principal reduction and geometric and
matching inputs remain explicit. Neither application uses a mixed-parameter
intertwining relation at the target.
