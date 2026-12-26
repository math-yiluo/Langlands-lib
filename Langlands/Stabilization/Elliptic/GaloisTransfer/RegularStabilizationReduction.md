# Regular elliptic stabilization from its five global inputs

`GaloisTransfer.RegularStabilizationReductionStatement` is the implication

$$
\texttt{RegularInnerFormStatement}\to\texttt{RegularExpansionStatement}\to
\texttt{EndoscopicPairExistenceStatement}\to
\texttt{EndoscopicPairCorrespondenceStatement}\to
\texttt{RegularCoefficientStatement}\to
\texttt{RegularStabilizationStatement}.
$$

The first two hypotheses are the statements of the namespace
`Langlands.Stabilization.Elliptic`. The other three and the conclusion are those of
`Langlands.Stabilization.Elliptic.GaloisTransfer`, for `GaloisEllipticTriple` and the
section `TripleSection` of [RegularCoefficient](RegularCoefficient.md). The conclusion
[RegularStabilizationStatement](RegularStabilization.md) keeps its own two hypotheses,
`GlobalTorusTateNakayamaStatement` and `TorusShaDualityStatement`, and its arbitrary
centralizer measures. The implication asserts nothing else.

## Origin

The statement isolates the passage from (9.6.5) to (9.6.6) in the proof of
Theorem 9.6 of Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), pp. 394–396, together with Lemma 9.7, pp. 396–397, in the
unstarred strongly regular form of [RegularStabilization](RegularStabilization.md).
Each hypothesis is one step of that passage.

- [RegularInnerFormStatement](../RegularInnerForm.md) compares $G$ with its
  quasi-split inner form $G_0$, the group `RegularSetting.J`. Among other things it
  makes the derived subgroup recorded in every `Choice` of $G_0$ simply connected.
  This is the hypothesis of the transfer, existence and correspondence statements
  below; Kottwitz assumes $G_{\mathrm{der}}$ simply connected in §9.6, p. 394.
- [RegularExpansionStatement](../RegularExpansion.md) is the unstarred analogue of
  (9.6.5), p. 395: the regular term is $\tau_1(G)$ times the finitely supported sum
  over regular pairs $p=(\gamma_0,\kappa)$ of the $\kappa$-orbital integrals.
- [EndoscopicPairExistenceStatement](EndoscopicPairExistence.md) is the existence
  half of Lemma 9.7: every regular pair comes from a class with strongly regular image
  on some elliptic triple.
- [EndoscopicPairCorrespondenceStatement](EndoscopicPairCorrespondence.md) is the
  uniqueness half of Lemma 9.7. It also counts the classes over a pair on one triple:
  their number is the order of the outer group `ExtensionDatum.Out` of the datum.
  This is the multiplicity $\lambda=|\mathrm{Aut}(H,s,\eta)/H_{\mathrm{ad}}(F)|$ used
  in passing from (9.6.5) to (9.6.6).
- [RegularCoefficientStatement](RegularCoefficient.md) concerns the coefficient
  $\iota(G,H)=\tau_1(G)\tau_1(H)^{-1}\lambda^{-1}$ of §9.4, p. 393. It identifies
  the two factors of the centre coordinates of a triple with the relative Tamagawa
  factors `groupTau` of $G$ and $H$, proves that these are positive, and writes
  $\lambda$ as the order of `ExtensionDatum.Out`.

The two remaining ingredients of the passage are not hypotheses. The assignment of a
regular pair to each endoscopic class with strongly regular image, §6.10(b), p. 384,
is `GaloisTransfer.RegularTransferStatement`, proved in the Library by
`GaloisTransfer.regularTransfer`. Transport of strongly regular elliptic
representatives along isomorphisms is `StrongRepresentativeTransportStatement`,
proved by `strongRepresentativeTransport`. The matching identity (9.3.1) is the
hypothesis `TripleSection.Matches` of the conclusion.
