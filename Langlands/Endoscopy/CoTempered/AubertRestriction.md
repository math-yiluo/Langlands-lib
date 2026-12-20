# Restriction of the co-tempered packet pairing along a Levi

`CoTempered.AubertRestrictionStatement` gives the character and occurrence calculations needed to use the co-tempered packet of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§4.4–4.5 and 5.4, in the argument of §6.3. The formulation is derived from the packet construction and the comparison of the two inductions in the proof of Lemma 6.3.2.

Write $X$ for the ambient Aubert row and $Y$ for the residual row of a presentation $p$. The rows use the same infinitesimal classes and duality on those classes. The first assertion is
$$
  \eta_X(\operatorname{pad}_{p}(s))=\eta_Y(s),
$$
where $\eta$ is `overlapSign`. On an old generator the multiset of infinitesimal classes attached to the generator is unchanged. The total multiset of classes of good blocks gains two equal copies for each new good block. Thus the parity of the total multiplicity of each class on the old generator is unchanged. Classes appearing for the first time have zero multiplicity on that generator. This explains why the correction character in `GoodFamily.coTemperedPacket` restricts.

The remaining assertions use `LocalSystem` at a fixed index and parameter and an assignment `X.Assigned J`. The old packet is `X.swap.old`. Its pairing is pulled back along the quotient equivalence before multiplication by the common correction character. Consequently separation of occurrences by the original tempered pairing gives separation by the new pairing.

For compatibility with induction, assume `L.PacketInput G` and `DualInduction X J R`. The latter supplies, for each presentation, a residual Aubert row assigned on the same table, the tempered subset condition there, and a presentation of the original tempered parameter with the same number of blocks. `Aligned` asserts that a residual component representative has a representative on the tempered side with both quotient images related by the swaps, including after padding. `DualSplits` asks for the direct sum of the duals of the tempered constituents on the actual normalized induction of the dual inducing class. It makes no comparison of their character values.

Under these hypotheses the conclusion is `R.Compatible x`. For each presentation there is an occurrence correspondence with a splitting on each inducing class, and the pairing on each matched occurrence restricts to the inducing pairing. The tempered relation supplies the original correspondence. The dual labels identify the new constituents, and the correction identity above transports the pairing restriction. The statement leaves alignment, the splitting under duality and the indicated properties of the tempered packets as separate inputs.
