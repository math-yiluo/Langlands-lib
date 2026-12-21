# Analytic inputs for simultaneous transfer

`LocalFamily.nonarchimedean_of_germs` is a conditional reduction of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i) and I.4.12, pp. 96–101, on the local family of orbital
quotients. Measures are fixed throughout as on p. 96. The conclusion is
`NonarchimedeanStatement` for the assembled diagram and its normalized
matching rows, including uniqueness, injectivity, the projected simultaneous
image and the cuspidal image. The proof uses `ProperPiecesStatement` and
`LocalNonarchimedeanStatement` as explicit implications.

## Inputs at the ambient and proper levels

`EllipticData` uses one locally compact zero-dimensional parameter space.
It asks for a class chart, individual matching germs for each top datum,
reverse matching germs for cuspidal families on the closed class locus and
finite separating blocks of regular rows covering the essential source
points. `top` patches the forward solutions using auxiliary cutoffs.
`comparison` applies the source cutoff construction to the reverse ones.
It takes coherent source measures, and uses the discriminant conjugacy law.
The inverse on elliptic evaluations is obtained from the blocks.

For each proper representative, `ProperData` gives a local family over the
same field with its own elliptic data and coherent measures. It includes the
identification of the relevant quotients and the Weyl action, comparison and
equivariance conditions of `Layers.LeviAction`. `ProperData.toLeviData`
uses the resulting individual transfers, regular determination, finite
inversion and local comparison. It does not require the simultaneous image
assertion for the smaller family.

## Assembly

For the ambient family the hypotheses also include the row laws,
compatibility of the normalized data, source geometry, local orbital lifts
using the source parameter of the chart, and the stable cuspidality
criterion for nested restrictions. Each proper pair has its own local
forward matching problem. Patching it supplies its transfer. The source
and target grading arguments give the inputs corresponding to I.4.2 and
I.4.12 (1)–(2). Applying the proper-piece implication gives detection and
lifting for the Weyl-invariant pieces. The local assembly implication then
uses the ambient inversion and reverse comparison to give the conclusion.

Construction of the charts, block coverage, the three types of local
germs, and verification of the geometric, measure, normalization and action
hypotheses on a given endoscopic system remain separate inputs. The proof
establishes the reduction under these assumptions.
