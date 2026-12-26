# Proof of the rational-point germ comparison

`Langlands.Endoscopy.Tempered.rationalGerm` proves
[`RationalGermStatement`](RationalGermStatement.md), the specialization to
rational-point induction of the scalar comparison in H. Atobe, W. T. Gan,
A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3
(AGIKMS), Appendix D.2 with the calculations of D.4–D.5. The proof combines
`rationalRemoval` (which proves `RationalRemovalStatement`), `pinnedHeredity`
(which proves `PinnedHeredityStatement`) and `inducedGerm` (which proves
`InducedGermStatement`), all in the namespace `Langlands.Endoscopy.Tempered`.

## Preparing the inducing data

`rationalGerm` transports the Levi packet condition, the dimension bound
and the hypothesis on a single embedded copy along the given subgroup
and character identifications (the private lemma `phaseTransport`).
`pinnedHeredity` gives the required cells for the restricted phase. The
Levi projection is continuous, so pullback of each admissible packet member
is smooth. Van Dantzig's theorem supplies the nonarchimedean group structure
on the target.

Apply `rationalRemoval` to these rational inducing data. This supplies
admissibility, the test of operator value one, finite splittings and the
comparison for every splitting equipped with a regular test. In particular,
the hypothesis on the embedded copy is independent of the chosen splitting.

## The regular test

The private lemma `compareGerms` constructs the regular test needed in this
last assertion. For each of the two Whittaker data, `rationalBorelHaar`
transfers second countability from the affine rational points by the
specified homeomorphism. Local compactness gives σ-compactness and Haar
regularity. Invariance of the modular character under the group isomorphism
and reductive unimodularity give right invariance for the original Haar
measures.

Now `inducedGerm` gives Fourier cancellation and realized charts on the
specified occurrence and target families. In its proof the two Kottwitz
ratios have the same torus numerator, with denominators
\(\epsilon_T(\psi)\) and \(\epsilon_{T'}(\psi)\), and the change of
normalization in `WeilData` uses \(\epsilon_T(\psi)/\epsilon_{T'}(\psi)\);
the resulting product of the Fourier transfer factor with the distinguished
nilpotent factor is one, which is the first conclusion of the statement.
Apply `GermComparison.test` on these charts. For the target label at each
datum, `EndoscopicPacket.degree` gives the same weight at the identity, and
`LowerStrong` gives the required unique generic member with trivial label.
The comparison from `rationalRemoval` now applies to every proportionality
constant on the original matching relation.
