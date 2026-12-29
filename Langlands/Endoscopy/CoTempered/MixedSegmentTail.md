# Segment data for the shortened induction

In the mixed step of [AGIKMS, §7.6, p. 132](https://arxiv.org/abs/2410.13504v3), the endpoint extraction in Theorem C.4.4(2), pp. 175–176, uses a segment of length $d$ and the part left after removing its upper endpoint. `MixedSegmentTailStatement` isolates two inputs to `MixedTailInduction` in the packet table formalism. It is a derived conditional statement. The local field, the general linear representation spaces and the cuspidal data here use universe zero.

`Full` specifies a segment $\Delta$ of length $d\ge 2$ on a cuspidal line of rank $r$ as measured by the table. `rest` is its initial segment of length $d-1$. The upper singleton, the rest and the interior have degrees $r$, $r(d-1)$ and $r(d-2)$ respectively, with the last segment used only for $d>2$. `Line` identifies the chosen segment heads, including the table endpoint and the representation $Y$ for the rest. It requires genuine induction columns $A$ for the full head and $R$ for the interior head, with $R$ the identity in the empty case. The identification with these heads is input, so no classification of the chosen table representations by their degrees is implied.

Assume the tower laws and `Charts`, which give upward availability of listed Levi subgroups and compatible refinements for the full split and both orders of the rest and interior. Given the cut, projection, two-stage induction, block and nested exchange and presentation count statements named in the Lean signature, the conclusion supplies

* irreducibility of the table endpoint,
* `MixedShortExchange.Step` for $R$ and $Y$, and
* a `MixedTailInduction.Source` for every stripped occurrence $b$ equipped with `MixedSegmentTail.Presentation`.

That presentation specifies a compatible packet induction inserting two copies of the selected label, its residual occurrence with the same code as $b$, the two parameter fibers and the full listed Levi in common coordinates. The parabolics agree by inclusions in both directions, and `Matches` compares the modulus, the residual projection and the general linear action. The conclusion adds the column multiplicities, the two listed stages, compactness of the second quotient and the projection to the endpoint and $Y$. This result concerns the source of the shortened induction. It does not construct the standard family on the target packet.
