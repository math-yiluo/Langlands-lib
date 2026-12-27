# Restriction of the proper sum to ordinary labels

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
uses an outside sum for each inducing representation. The larger
domains of §7, pp. 98–100, and the proper term (10.21) in §10,
pp. 144–146, motivate the following calculation for Corollary 10.8.
It describes how the discrete comparison on proper Levis propagates
to the proper sum, assuming the label and induction identifications.

## Embeddings

`OrbitMeasure.Extension` embeds the ordinary target classes into
an enlarged label space and the ordinary discrete classes on each
proper Levi into the corresponding enlarged discrete set. For every
relative twist of an ordinary discrete class, the enlarged multiset
must be the image of the ordinary multiset under the target embedding.

Injectivity preserves each constituent count. The map `copies`
keeps the Levi, twist and copy number, applying the discrete embedding
to the inducing class. Every copy above an embedded target whose
inducing class is in the discrete image is in its range. Above a
target outside the image, no copy can have an inducing class in the
discrete image.

## Outside sums

`Outside` assigns outside labels to each proper Levi, discrete
coefficients to pairs and ratios to outside labels and twists.
`Agreement` embeds each ordinary spherical fibre into those labels.
It requires equality with the adelic `aDisc` on the embedded pairs,
zero on extra labels and on missing inducing classes, and agreement
with the `OutsideData` ratios at the corresponding parameters.
There is no condition on a ratio multiplying an extra zero
coefficient.

Reindexing the outside sum gives the ordinary `OutsideData.weight`
on the discrete image. The other weights vanish. Reindexing again
over `copies` gives `inside`, with the same Weyl factor for each
occurrence, and `off` gives zero outside the target image. These
identities use `tsum` and do not assert absolute convergence.
For a summable ordinary proper series, `proper` adds the separate
diagonal series and deduces
$$
 P_{\rm enlarged}(\iota\pi)
   = \operatorname{spectralCoefficient}(\pi)
      -\operatorname{diagonal}(\pi).
$$
This retains proper occurrences even at a discrete target. The
identification of the enlarged sum with the endoscopic coefficient
difference and the discrete comparison itself are separate inputs.
