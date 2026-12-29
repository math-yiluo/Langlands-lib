# Actions in endpoint coordinates

In the GL calculation behind AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176, the two endpoint orbits read the block Levi in opposite orders. `StarSegmentActionsStatement` derives the representation comparison `Head.Action` from the two coordinate maps. Fix a head of $\Delta$, a radical $U$, a subgroup $M$ and a homomorphism $f$ from $M$ to the product of the extracted and remaining general linear groups. The desired action is the external tensor of the actual representations $P,R$, pulled back along $f$.

* `LastChart` at $q=\operatorname{length}(\Delta)-1$ identifies $U$ with the standard unipotent subgroup and embeds $M$ in the Levi with its ordinary coordinates. The head at the last singleton is $P$, and $R$ realizes the initial segment of length $q$.
* `FirstChart` at $q=1$ has the same subgroup conditions for that split. The first output of $f$ is the automorphism $a$ of the second block, and the other output is the first block. The pullback of $P$ along $a$ realizes the first singleton. The terminal segment is realized by $R$.
* `PointChart` applies when the segment has length one. Here $U$ is trivial, $f(z)=(a(z),1)$, the pullback of $P$ realizes the singleton and $R$ has dimension one.

The first two cases require length greater than one. The charts include the rank identifications needed to interpret their coordinates. The coordinates and subgroup conditions remain hypotheses.
