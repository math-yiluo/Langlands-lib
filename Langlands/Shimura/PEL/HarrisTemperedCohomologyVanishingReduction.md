# Tempered cohomology vanishing from its three inputs

The module `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingReduction`
derives `HarrisTemperedCohomologyVanishingStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs` from the three propositions
of `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs`, whose Markdown
page describes them and their sources.

## Statement

`HarrisTemperedCohomologyVanishingReductionStatement D C ρ`, for a
finite-dimensional coefficient `ρ`, is the implication
\[
\texttt{HarrisFinitePartInfinitesimalCharacterStatement}\ D\ C
\ \to\ \texttt{HarrisCohomologyInfinitesimalCharacterStatement}\ D\ C\ \rho
\ \to\ \texttt{HarrisTemperedCohomologicalDiscreteSeriesStatement}\ D\ C\ \rho
\ \to\ \texttt{HarrisTemperedCohomologyVanishingStatement}\ D\ C\ \rho .
\]
All five universe levels `u v w a h` are free, and the representations in the four
propositions live in the same universe `h`. In words: the existence of an
infinitesimal character on the `K_∞`-finite vectors of a representation with a
central character, Wigner's lemma for the whole centre of \(U(\mathfrak g)\)
(Borel–Wallach I.5.3(ii)) and the classification of tempered
representations with cohomology (Borel–Wallach III.5.1, III.5.2(iii)) imply that the
relative Lie algebra cohomology \(H^i(\mathfrak g,K_\infty;\pi\otimes\xi)\) vanishes
in every degree for a tempered representation \(\pi\) with central character
\(\chi^{-1}\) that is not a member of the discrete-series packet.

## Proof

`harrisTemperedCohomologyVanishingReduction` proves the statement. Let \(\xi\) be
irreducible with central character \(\chi\), let \(\mu\) be a Haar measure on the
norm-one slice \(G_1\), and let \(\pi\) (`P`) be tempered with central character
\(\chi^{-1}\) and not a packet member. Fix a degree \(i\) and suppose that
`relativeCohomology D C ρ P i` is not a subsingleton; by
`not_subsingleton_iff_nontrivial` it is nontrivial.

1. The first premise, applied to the central character \(\chi^{-1}\) of \(\pi\),
   gives `HasInfinitesimalCharacter P.lie`.
2. The second premise, applied to the irreducibility of \(\xi\), its central
   character \(\chi\), the central character \(\chi^{-1}\) of \(\pi\), the
   infinitesimal character of step 1 and the nonzero cohomology in degree \(i\),
   gives `HasDualInfinitesimalCharacter D C ρ P`.
3. The third premise, applied to \(\chi\), \(\mu\), the central character of \(\pi\),
   the temperedness, the infinitesimal character of step 2 and the nonzero
   cohomology, makes \(\pi\) essentially discrete series.

The conclusion of step 3, the central character \(\chi^{-1}\) and the conclusion of
step 2 are the three conjuncts of
`IsPacketMember D C ρ μ χ P`, contradicting the hypothesis that \(\pi\) is not a
packet member. So the cohomology in degree \(i\) is a subsingleton.
