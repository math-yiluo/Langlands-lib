# The shifted truncation obstruction

Write $\nu$ for the unit twist by the normalized absolute determinant. For each of a finite family of segments $\Delta_i$, choose a terminal truncation $A_i$ and an initial truncation $B_i$. Either choice may be empty. A nonempty terminal truncation is a segment whose support lies in the prescribed support and contains its last member. An initial truncation contains the base instead. The empty choice `none` has empty support.

`segmentTruncationObstruction` proves that if

$$
\varnothing \ne \bigcup_i \operatorname{supp} B_i
= \nu\left(\bigcup_i \operatorname{supp} A_i\right),
$$

then two of the original segments are linked. The unions are ordinary sets, so repetitions do not change the hypothesis. This is the all-field version of the interval argument in `Langlands.Representation.Classification.SegmentTruncationObstructionProof`.

## Proof

Assume there is no linked pair. On any integral twist line meeting the terminal union, the exponents in the union form a nonempty finite set. This uses `cuspidalIntegralTwistFreeness` and the integral coordinate description of segment supports. Choose a maximal exponent and take its class $\rho$ as coordinate zero. Then $\rho$ lies in some $A_i$, while $\nu\rho$ lies in no terminal truncation. Since $A_i$ contains the last member of $\Delta_i$, the interval for $\Delta_i$ ends at zero.

Some $B_j$ contains $\nu\rho$. The intervals for $\Delta_i$ and $\Delta_j$ overlap or abut. The linkage criterion in `SegmentIntervalLinkage` forces containment, and $\Delta_j$ reaches coordinate one, so it contains $\Delta_i$. Write $a$ for the starting coordinate of $\Delta_j$. Its base belongs to $B_j$, so coordinate $a-1$ lies in some $A_k$. A second application of the same criterion forces $\Delta_k$ to contain $\Delta_j$, since it reaches strictly to the left of $a$. The interval for $A_k$ now contains $a-1$ and the end of $\Delta_k$, hence also coordinate one. This contradicts the choice of $\rho$.
