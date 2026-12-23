# Root specialization of the signed cover datum

`admissibleRoots` proves `AdmissibleRootsStatement`. For a maximal torus split by the coefficient extension, each index is a member of `TransferFactor.rootFinset`. Equality of two such indices is equivalent to equality of their underlying characters. This identifies the conditions that a Galois automorphism fixes an index or takes it to its opposite. Taking quantifiers over the same automorphisms gives the symmetry criterion, both fixed-unit subgroups and the two-conjugate norm test. A case split on the norm test identifies the two formulas for the quadratic sign.

To compare χ-data, the proof transports the multiplicativity, equivariance, inversion and quadratic restriction conditions through these identifications. Quantification over roots in the finite set is equivalent to quantification over the subtype. Finally, the fixed-unit subgroup equality identifies the domains of continuity.

This specializes the definitions of T. Kaletha, *On L-embeddings and double covers of tori over local fields*, §2 p. 1235 and §3.2 before Definition 3.2.1 pp. 1240–1241, to the root inclusion, in the normalization of `Langlands.Endoscopy.TransferFactor.Toral`. The source is `kaletha-tori-double-covers-2026`, SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
