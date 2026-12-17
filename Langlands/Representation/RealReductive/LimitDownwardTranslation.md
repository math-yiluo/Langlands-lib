# Limits as downward translations of regular discrete series

Fix a connected group, a compact Cartan and a positive system $Δ$.
Write $X_π$ for the canonical Harish-Chandra module of a Hilbert
representation $π$. The relation `IsDownwardTranslation ht hΔ lam μ π δ`
asks for an irreducible finite-dimensional Hilbert factor $F$ of bottom
weight $-μ$ such that $X_δ$ is equivalent to the entire generalized central
block of $X_π ⊗ X_F$ at $λ$. The parameters in this relation alone impose
no condition on the infinitesimal character of $π$.

This is a reformulation of the tensoring operation in `IsLimitOfDiscreteSeries`.
For $λ$ dominant, `isLimitOfDiscreteSeries_iff_downwardTranslation` says that
$δ$ is a limit at $(λ,Δ)$ precisely when it is such a translation of a discrete
series at $λ+ν$ by a dominant analytically integral shift $ν$. Regularity of
$λ+ν$ is part of `IsDiscreteSeriesOfParameter`. The measure and Borel
structure on the zero group are existentially quantified as in the original
definition.

In the forward direction, uniqueness of both Harish-Chandra actions and
of the central character puts the tensoring data in canonical form. The
lowest vector is cyclic by connectedness and irreducibility of the finite
factor, so the cyclic lowest weight theorem gives the required weight bound
and line. The tensoring map gives an equivalence with the full block by
`GKModule.isEquivalent_translation_of_tensoringImage`. Conversely,
`GKModule.isTensoringImage_of_equivalent_translation` composes the
equivalence with block inclusion and computes its range by surjectivity.
The bottom vector gives the required annihilation by negative root spaces.
`isAnalyticallyIntegral_sub_rho_of_regular_shift` recovers integrality of
$λ-ρ_Δ$ from the regular parameter and the integral shift.

For any dominant analytically integral $μ$, `exists_hilbertBottomFactor`
applies `exists_compactCartanTranslationFactor` to $-μ$ and the opposite
positive system. Negation of the coroot vector gives dominance there. Its
cyclic highest vector is a lowest vector for $Δ$, so the Hilbert realization
of `CompactCartanBottomModel` applies. For admissible $π$,
`exists_admissible_downwardTranslation` then realizes the block by an
admissible Hilbert representation using
`GKModule.exists_admissibleHilbertModel_translation`. This existence result
allows the zero block.
