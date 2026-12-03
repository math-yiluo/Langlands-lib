# The parabolic functors of the whole cover in the standard Levi family

`kpStandardLevi_univ` identifies the covered standard Levi indexed by all simple roots with the whole cover. With no interior cuts, every pair of coordinates belongs to the same block. `kpStandardLeviUnivEquiv` specializes `kpWholeLeviEquiv` to the local-field cover. It is the inclusion of the whole Levi with its subspace topology.

`kpAmbientJacquetIso` identifies the underlying smooth module of the genuine normalized Jacquet module with the result of Jacquet restriction in the standard Levi family. Both models localize at the trivial character of the lifted radical and use the inverse half modulus. The ambient group comparison carries the same vector representatives to one another and the Levi subgroup comparisons cancel.

`kpAmbientInductionIso` similarly compares an induced genuine representation, read on the top Levi, with induction in the standard Levi family. The split radical is a limit of compact subgroups, hence its inner modulus is trivial. `ClosedSemidirect.Character.normalizedInductionIso` then identifies the two normalized inducing actions. Precomposition by the inclusion of the top Levi transports the induced functions.

`isKPQuasicuspidal_iff_isKPStandardCuspidal` compares cuspidality in the two models. A proper parabolic corresponds to a proper root subset. The underlying carrier of normalized localization at the trivial character is linearly equivalent to ordinary radical coinvariants, so the Jacquet comparison preserves their vanishing.

The comparisons identify implementations of the normalized parabolic functors on these covered groups in Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, §5.1, printed p. 1067 (PDF p. 27). They use the actual closed split radical and its Haar conjugation modulus. [Journal article](https://doi.org/10.1090/ert/659)
