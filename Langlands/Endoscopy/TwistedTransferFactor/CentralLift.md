# Central lifts for the auxiliary relative quotient

`CentralLiftStatement` asserts that a geometric point of the group in a z-extension is central if and only if its image is central. Every central geometric point downstairs admits a central lift. Consequently, compatibility of the two auxiliary tori on centres can be tested on the two norm maps into the endoscopic group.

Let $1\to Z_1\to H_1\xrightarrow{p}H\to1$ be a z-extension in characteristic zero. Use points over an algebraic closure of the base field. The statement gives $p^{-1}(Z(H))=Z(H_1)$ and $p(Z(H_1))=Z(H)$ for the abstract centres of these groups of points.

For two [auxiliary tori](AuxiliaryTorus.md) over the same z-extension and with the same source automorphism and derived cover, let $P,Q$ denote their norm data. By [AuxiliaryExact](AuxiliaryExact.md), `CompatibleCenters` is the criterion for exactness in the middle of the relative quotient sequence. The equivalent condition here is that for every pair $(t,s)$ identified with the identity in the original relative torus quotient, $P.\mathrm{norm}(t)$ is central in $H$ and $Q.\mathrm{norm}(s)$ is its inverse. This is precisely membership in `centralAnti P.norm Q.norm`. The equivalence removes the quantification over lifts. It leaves the norm comparison on the original centre to be checked for the embeddings in use.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23 for z-pairs and §4.4 p. 42 for the relative quotient sequence. The centre criterion is a consequence of reductivity and the central kernel in this setting.
