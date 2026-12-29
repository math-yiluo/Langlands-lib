# Orbital matching for a fixed packet assignment

`Langlands.Endoscopy.Classification.PacketTable.Orbital.PacketMatchingStatement` specializes the two character relations in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§1.2, 1.5–1.6, pp. 16–17 and 19–23. The source of the quantifiers is (ECR1), (ECR2) and Remark 1.6.1. The coordinate constructions and conditional comparison here are derived from these formulas and [LocalPackets](LocalPackets.md). They apply over a nonarchimedean local field of characteristic zero.

## A single rational datum

`Datum` uses a rational source with automorphism $\alpha$ and trivial twisting character, and an ordinary target $H$. The latter has identity twist, trivial auxiliary projection and character and the full rational stable stabilizers of [AubertRational](AubertRational.md). We supply the norm relation, compatible orbital measures, convergent integrals, complete transversals and nonzero transfer factors with their covariance. The stable test of a Schwartz–Bruhat function is `Rational.test`.

`Whittaker` is `Transfer.MatchesPrime` on these tests. For every regular target row, the stable sum must equal the sum over matching rational source classes of the raw orbital integral times

$$e\,(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}.$$

This includes the equation with empty source sum. It uses all transversals, the full source stabilizer and the local measure comparison of [Transfer.Matching](../Transfer/Matching.md). The convention is that of [Transfer.Conventions](../Transfer/Conventions.md), Kottwitz–Shelstad (2012), (5.4.1) and (5.5.2). The prime terms and the nonzero scalar $e$ are inputs. In the intended application one evaluates the terms for the chosen datum and pinning and includes the Whittaker epsilon factor and any common twist determinant in the raw scalar. On each related pair the hypothesis `normalized` is precisely

$$N.\mathrm{twistRoot}\, A.\Delta=e\,(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II}.$$

It compares individual coefficients before the discriminant quotient. `Equations` instead uses the normalized orbital integrals of the stable and source rows with a specified system of representatives. No comparison of matching predicates is a hypothesis.

## Coordinates and tests

`Principal` identifies the twisted general linear source in the coordinate $g\theta\leftrightarrow g$ and the ordinary target with the identity subgroup of the packet group. Both point identifications preserve Haar measure and the first intertwines the twists. The maps pull back the GL test and the restriction of the connected test, respectively. The table predicate uses the rational rows of [AubertMatching](AubertMatching.md). The statement gives the two directions of comparison with `Whittaker` and the `UsesMatchingData` condition of [AubertPacketRows](AubertPacketRows.md).

`Ordered` uses an element $r$ of the full group $G$ and an isomorphism $p$ onto $G^\circ$. The automorphism on rational source points corresponds to conjugation by $r$. The map $f\mapsto [z\mapsto f(p(z)r)]$ is applied to the **full** ambient test. The source Haar measure goes to the restriction of the full Haar measure to $G^\circ$. On the target the measure goes to the product of the two restricted Haar measures in order. The target test of $(h_+,h_-)$ at $z$ is $h_+(q(z)_+)h_-(q(z)_-)$ under this product isomorphism $q$.

`Ordered.Matches` tests an arbitrary function on the product by its values in these connected coordinates. It asks for a Schwartz–Bruhat function there with those values satisfying `Equations`. On `B.S.tensor` of the two connected tests the comparison with `Whittaker` is an equivalence. There is no assertion of matching for every source test by a decomposable tensor. No simultaneous image criterion, projection to all invariant tests or generation by pure tensors is needed to compare a given pair. Those questions are separate from the maps in [LocalReferenceCharts](LocalReferenceCharts.md) and [OrderedImage](OrderedImage.md).

For the full even orthogonal group the chart requires $r\in G^\circ$ exactly for $s\in A_\psi^+$. The supported source tests of [ECR.Distribution](../ECR/Distribution.md) map bijectively to the rational tests. On each group restriction identifies the connected tests bijectively with all subgroup tests. In particular both factors of the product are free to vary independently.

## Varying the ordered datum

Fix one `B : PacketTable K` and transfer data `D` for its embeddings, principal representation and extension and initial choices. An `Atlas F D` assigns optional coordinates to each principal key and embedding and to each ordered triple of groups and embedding. `U.table` installs the row predicates at these entries. Uncharted entries retain their old predicates and receive no geometric conclusion. `Charts F D c` specifies entries of this one atlas at the principal embedding and the embedding of `c`. `Charts.single` builds such an atlas from just the two charts and the component condition.

The template and installed transfer have identical embedding types and induction laws. `lift` preserves both keyed factors, the two characters, the embedding and its induction proof. Every choice for the installed transfer is the lift of its `lower`. For a split given before choosing keys, `prescribe` needs keys whose group indices and twisted block multisets agree with the two supplied factors. `side` uses the decomposition at each of these keys. This retains multiplicities without identifying possibly different types of summand occurrences. Transport of the pair consisting of the embedding and its induction proof uses just the two group equalities. In particular the character conditions of [ECR.Split](../ECR/Split.md), including the symplectic determinant and unitary parity conditions, are retained.

`select` updates only the choice at $(x,s)$. The installed matching predicates are fixed. For `C : Charts F D c`, `C.table.E x s` is the endoscopic datum `C.datum` of the lifted choice. Both packets come from `B` by `B.endoscopic`. ECR1 for the installed data in row coordinates is equivalent to `PrincipalIdentity`. ECR2 on these same data gives `OrderedIdentity` when `D.choice x s = c`. For any prescribed `c` the sufficient hypothesis is ECR2 on the selected data in row coordinates. Thus an assertion for all prescribed choices uses the table identities for those selections. One initial selection alone gives no change-of-embedding principle. For fixed `c` and supported $f$, equality of the packet products for two matching pairs is a separate conclusion.

Both identities use [LocalIndex](LocalIndex.md). The sum is over packet occurrences, the character is evaluated on the class of $s+s_\psi$, and the denominator is the actual subgroup index. On the principal target and each ordered factor $s=0$ in this sum. The hypothesis `ZeroAction` is the zero-dimensional point identification of [LocalPadicPlane](LocalPadicPlane.md). The group of linear automorphisms of the zero space is trivial, so the actual index at split $\mathrm O(0)$ is one. `Transfers.row` incorporates the change from this normalization to the formal row index two at precisely this endpoint.

## Inputs to a classical realization

The comparison uses supplied charts. To apply it to a classical family one must identify the points, twists, coset, Haar measures, transversals, norms and factors with those of the indicated embeddings, including the pinned interpretation of the terms and scalar. One must also realize the general linear representation and normalized extension, the packet assignment and its character identities in row coordinates, and coverage by keys of the desired twisted parameters. The abstract embedding index alone carries no map to algebraic data. The statement constructs neither these realizations nor transfer existence. It is restricted to the ordinary target and trivial source character specified above.
