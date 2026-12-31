# Independence of the quasi-split transfer factor at infinity

`Langlands.Endoscopy.TransferFactor.Arch.Weil.deltaZeroIndependence` proves
[`DeltaZeroIndependenceStatement`](ArchRelativeStatements.md). For a field
isomorphic to $\mathbb R$ or $\mathbb C$, fix the
[Weil transfer data](WeilRelativeStatements.md), an absolute value and a
pair $(\gamma_H,\gamma_G)$ with $\gamma_G$ strongly regular. For any two
witnesses of `Arch.IsQuasiSplitChoice` the [product](ArchFactors.md)

$$
\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}
$$

has the same value. This compares given witnesses. The rational splittings
in the transfer data stay fixed. The auxiliary splittings used to construct
the two $\chi$-data embeddings may change.

This is the quasi-split remark following Theorem 3.7.A in R. P. Langlands
and D. Shelstad, *On the definition of transfer factors* (1987), §3.7,
pp. 28–29 of `langlands-shelstad-1987-definition-transfer-factors`
(SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
The paper distinguishes the dependence of the absolute factor on the
chosen $F$-splitting from its independence of the auxiliary choices.

## The four comparisons

`deltaZeroIndependenceOfDuality` combines the [intermediate
claims](ArchComparisonSteps.md) using sign duality. The theorem
`deltaZeroIndependence` supplies this input explicitly with
[`Arch.torusDuality`](ArchDualityProof.md). Thus the theorem has no extra
duality hypothesis. In [ArchFirstComparisons](ArchFirstComparisons.md),
`deltaZeroIndependenceReduction` constructs three intermediate choices
and proves their admissibility. Starting from $c$ and ending at $c'$, it
composes the following equalities.

1. **Transport to the tori and embedding of $c'$.** Strong regularity and
   the comparison of endoscopic roots give the centralizer bounds needed
   for [transport](ArchTorusComparison.md). The splitting invariant and
   the conjugacy invariant acquire the same correction on the simply
   connected torus. The inverse pairing in $\Delta_{III_1}$ cancels that
   correction in $\Delta_I$. The root bijections preserve $\Delta_{II}$
   and the discriminants, hence also $\Delta_{IV}$ with its `placePower`
   exponent. Functoriality of the torus correspondence preserves the
   pairing in $\Delta_{III_2}$.
2. **Replace the $a$-data.** The [change of splitting invariant](ArchADataChange.md)
   multiplies $\Delta_I$ by the product of $\chi_\alpha(a'_\alpha/a_\alpha)$
   over symmetric Galois orbits outside $H$. The multiplier for
   $\Delta_{II}$ is its inverse.
3. **Replace the $\chi$-data and Weil characters.** The change cochains
   on $H$ and $G$ modify the comparison cocycle by their quotient. The
   orbit calculation for the torus correspondence gives inverse changes
   in $\Delta_{II}$ and $\Delta_{III_2}$. If a relevant root argument
   vanishes, both products vanish directly.
4. **Compare the auxiliary splittings and dual embeddings.** After
   reindexing, the [splitting comparison](ArchSplittingComparison.md)
   identifies $s_T$ and relates the two $\chi$-data embeddings by
   conjugation. The cocycle in $\Delta_{III_2}$ changes by a coboundary,
   which pairs trivially. The other four factors agree.

The comparisons use the [sign pairing](ArchSignProperties.md) and its uniqueness
for fixed classes. For $\Delta_{III_2}$, repinning and the existence,
uniqueness and braid relations of simple Tits representatives give
coherence of the embeddings. `deltaIIITwoFromCoherence` then gives both
the cocycle class comparison and uniqueness of the paired value.
