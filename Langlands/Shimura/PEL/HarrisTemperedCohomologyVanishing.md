# Vanishing of tempered relative Lie algebra cohomology outside the packet

The module `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishing` proves
`Langlands.Shimura.KottwitzReal.HarrisTemperedCohomologyVanishingStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`.

## Statement proved

`harrisTemperedCohomologyVanishing D C ρ`, for a finite-dimensional coefficient `ρ`
and with the five universe levels `u v w a h` free, has the type
`HarrisTemperedCohomologyVanishingStatement.{u,v,w,a,h} D C ρ` and takes no other
hypotheses. In words: let \(\xi\) (`ρ`) be an irreducible algebraic coefficient with
central character \(\chi\), let \(\mu\) be a Haar measure on the norm-one slice, and
let \(\pi\) (`P`) be a tempered representation of the real points of the Harris
similitude group with central character \(\chi^{-1}\) that is not a member of the
discrete-series packet `IsPacketMember D C ρ μ χ`. Then the relative Lie algebra
cohomology \(H^i(\mathfrak g, K_\infty; \pi \otimes \xi)\)
(`relativeCohomology D C ρ P i`) is a subsingleton in every degree \(i\). This is the
vanishing of Borel–Wallach I.5.3 and III.5.1–5.2: nonzero cohomology forces equal
infinitesimal characters, and a tempered representation with the infinitesimal
character of a regular coefficient and nonzero cohomology is essentially discrete
series.

## Proof

The proof is the application of `harrisTemperedCohomologyVanishingReduction`
(module `Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingReduction`), which
derives the statement from the three propositions of
`Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs`, to the three Library
theorems proving these propositions:

1. `harrisFinitePartInfinitesimalCharacter`
   (module `Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof`) proves
   `HarrisFinitePartInfinitesimalCharacterStatement D C`: the centre of the enveloping
   algebra acts by scalars on the `K_∞`-finite vectors of a representation with a
   central character.
2. `harrisCohomologyInfinitesimalCharacter`
   (module `Langlands.Shimura.PEL.HarrisCohomologyInfinitesimalCharacterProof`) proves
   `HarrisCohomologyInfinitesimalCharacterStatement D C ρ`: nonzero cohomology gives
   `HasDualInfinitesimalCharacter D C ρ P` (Wigner's lemma, Borel–Wallach I.5.3(ii)).
3. `harrisTemperedCohomologicalDiscreteSeries`
   (module `Langlands.Shimura.PEL.HarrisTemperedCohomologicalDiscreteSeriesProof`)
   proves `HarrisTemperedCohomologicalDiscreteSeriesStatement D C ρ`: under these
   hypotheses, a tempered representation with nonzero cohomology satisfies
   `P.IsDiscreteSeries μ` (Borel–Wallach III.5.1, III.5.2(iii)).

The reduction's own proof argues by contradiction: nonzero cohomology in some degree
would supply the three conjuncts of `IsPacketMember D C ρ μ χ P`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and
representations of reductive groups*, 2nd edition, Mathematical Surveys and
Monographs 67, American Mathematical Society, 2000: Theorem I.5.3, Theorem III.5.1 and
Proposition III.5.2.
