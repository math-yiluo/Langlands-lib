# The distinguished component value for consecutive chains

This is the sign calculation for the final case of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition 5.1.2, §§5.2–5.3](https://arxiv.org/abs/2410.13504v3). It uses a Weil decomposition and evaluates an individual character of the component quotient. The packet from the tempered side is expressed on the presentation after interchange of the two copies of $\mathrm{SL}_2$, so the lengths are the Arthur dimensions of the displayed blocks.

`Parameter.generatorValue` evaluates the character at the image of each occurrence generator. Each generator added to itself is zero coordinate by coordinate, so these complex values square to one. Evaluating at `sArthur` therefore amounts to multiplying the generator values at the even lengths, by additivity of the quotient and the character law.

Write $L$ for the multiset of infinitesimal constituents of the chosen half of the paired part. `WeilDecomposition.pairCount_blocks` separates $L$ and its conjugate dual from the stable family of good weight strings. This adds exactly $|L|$ pairs, even when the same class occurs in both parts. On the remaining family, assume the consecutive lengths and alternating character values of `IsCuspidalChain` over each occurring base. The product formula `cuspidal_sign` then gives

$$
R.\mathrm{sign}(P.\mathrm{blocks})=(-1)^{|L|}\chi(s_{\widehat\phi}).
$$

For an occurrence with representation sign $(-1)^{|L|}$, multiplying again by that sign gives the equation of Proposition 5.1.2 with the computed parameter sign. In `star_cuspidal` the paired part is empty and the representation sign is assumed to be one. The proof uses no sign identity from `WeilAubert`. Establishing the hypotheses from supercuspidality, the reductions to this case, and the identification of the computed parameter sign with the representation-theoretic normalization are separate steps.
