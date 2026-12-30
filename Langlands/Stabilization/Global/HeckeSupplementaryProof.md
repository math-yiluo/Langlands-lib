# From rows and lifted actions to supplementary localizations

`heckeSupplementary` proves `HeckeSupplementaryStatement`. For a fixed
spectral index and an initial finite set, apply `HeckeOutsideVectorsStatement`
with predicate `RowsAt`. The Hecke stages provide compatible levels.
Cofinality supplies the chosen datum with its level inclusion, and each
row model supplies a tensor model. We therefore obtain a localization
with the spectral index active and the initial places included.

Apply `HeckeComparisonRowsStatement` with its marking of the local
rows. `HeckeLocalizationStatement` gives the product inputs and finite
blocks. The local presentation identifies the leading orbits and the
entries by `HeckeLocalRowsStatement`.

For each nontrivial supplementary label at the distinguished member,
`AtPlace.trivial` excludes the center for its lift. Apply
`LiftedDescentStatement` to the given placement. This gives an
unmarked occurrence and a proportionality on all local families.
The equivalence of markings from the comparison now shows that this
occurrence belongs to a nontrivial orbit in the presentation. These
facts complete the `AtLocalization` record.

Finally take the inducing blocks supplied for each finite list and apply
the second part of `LiftedAverageStatement` with the Fourier and trace
identities. The resulting realizations give `AtPlace.StandardModels`.
