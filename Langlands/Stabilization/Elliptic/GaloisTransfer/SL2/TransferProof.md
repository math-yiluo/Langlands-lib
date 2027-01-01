# Transfer and coefficients of regular elliptic pairs of SL₂

`Langlands.Stabilization.Elliptic.GaloisTransfer.SL2.transfer` proves
[`TransferStatement`](Transfer.md) over every number field. It applies to any
trace index and compatible bijection from elliptic traces to strong classes,
any matrix dual model of SL₂ and any section of the equivalence classes of
general elliptic triples.

The proof applies [`transfer_of_existence`](TorusTriple.md) to the four
general results [`regularTransfer`](../RegularTransferProof.md),
[`endoscopicPairCorrespondence`](../EndoscopicPairCorrespondenceProof.md),
[`regularCoefficient`](../RegularCoefficientProof.md) and
[`endoscopicPairExistence`](../EndoscopicPairExistenceProof.md).

For each quadratic extension, `endoscopicPairExistence` realizes a pair
with nonidentity Kottwitz element at one regular point of the norm-one
torus. A dual root of the endoscopic group would have value one on the
endoscopic element, whereas each ambient coroot generates the cocharacter
lattice and has nontrivial value there. Thus the endoscopic group is the
torus. The same torus identification gives the transfer for every regular
point and passes to the representative in the chosen section.

For the identity Kottwitz element, [the neutral transfer](NeutralTransfer.md)
uses the principal triple. [The index construction](TransferAssembly.md)
uses regular transfer and the correspondence of pairs to show that these
representatives exhaust the active ones. The trace fibre of a regular
torus point consists of the point and its inverse, which also recovers the
quadratic extension and separates the torus indices.

[The coefficient calculation](TransferCoefficient.md) applies to **every**
transfer index. The correspondence identifies the outer group orders with
the fibre sizes, one for the neutral transfer and two for a torus. The
relative Tamagawa factor of SL₂ is one, and that of the endoscopic group
is one and two respectively. The coefficient formula therefore gives one
for the principal triple and $1/4$ for each torus, equal to `D.iota` for
every matrix datum `D` of that extension.
