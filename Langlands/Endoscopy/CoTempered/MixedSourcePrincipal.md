# Principal transfer at the mixed source

The [key change](MixedComparisonPair.md) used for the auxiliary comparison in [AGIKMS §7.6, step (c)](https://arxiv.org/abs/2410.13504v3) carries a twisted general linear complex from a key $x$ to a key $y$. To compare characters one first needs the principal transfer identity at $x$. `MixedSourcePrincipalStatement` is an internal reduction for this step. It imposes no co-temperedness condition on $x$.

Assume the twist at $x$ is involutive. Use the complex of the key change, with both coordinate maps taken at $x$. There is a choice of twisted block Levi charts for all reflection-stable cuts. For any such choice, take a model of duality and ordered cuts at component zero at $x$, relabelled by the packet rows. Assume the following.

* The model satisfies its induction identity for the ambient cuts.
* For each standard label and irreducible representation, the induced Jacquet module on the connected group has finite length and satisfies [the orientation condition](MixedSourceOrientation.md) with its mate.
* The source matching relation has a presentation by separated rows closed under independent changes of representatives, and for this presentation the chosen charts satisfy [the ray hypotheses](MixedSourceRays.md) over a specified local field. This presentation can be chosen independently of the witnesses used to build the key change.

Then the six source Levi comparisons of [the charted principal calculation](MixedChartedPrincipal.md) hold and the twisted distribution of the key change satisfies `PrincipalAubert` for the extended input character and the duality of the given model. The conclusion concerns the source principal transfer. Application to a particular parameter still requires the ordinary data and the geometry of the rays.
