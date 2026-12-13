# Agreement of the outside spectra of KP lifts

`kpOutsideSpectrum` extracts the parameter function used for a member of
`KPSphericalCuspidalFamily` in `KPInvariantSpectralExpansionStatement`.
The exceptional set of its spectral system is contained in the finite test
set $V$, so its eigenvalues are defined at every place outside $V$.

`kpOutsideSpectrum_eq_of_lifts` proves that two such functions coincide if
the two realizations lift the same subspace at every place outside $V$ in
the sense of `IsKPFinitePlaceGlobalLift`. It uses the Steinberg coefficient
identity and continuity of both directions of the completion identifications.
The assertion concerns overlapping lift fibres. It does not construct a lift
or assert that equality of parameters implies lifting.

## Proof at a single place

`IsKPFinitePlaceGlobalLift.eigenvalues_eq` compares two attached systems at
one common unramified place. The proof uses the following three facts.

1. An attached system is witnessed on the given realization by
   `CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff`. Its actual
   local component is irreducible and admissible there. The inclusion into
   the full local representation pulls back the isotypic condition of a
   linear lift witness. Thus this witness, after pullback to the finite
   completion, is equivalent to the local component by
   `CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top`. The spherical
   Hecke spectrum on that component gives `HasSphericalSpectrum` by
   `hasSphericalSpectrum_of_hasSphericalHeckeSpectrum`.
2. The homeomorphism conditions for the two local splitting data force their
   topologies to agree by `kpLocalTopology_eq`. Transfer both lifts to the
   first splitting. The two irreducible admissible covered representations
   act isotypically on the same subspace. By
   `IsKPL2RightTranslationIsotypic.nonempty_equiv` they are equivalent, so
   `IsKPCharacterLift.of_equiv_left` gives a common covered source.
3. The linear completion map is surjective, so pulling back preserves
   irreducibility. `CompletionPadic.completion_topology_eq` transfers
   continuity to the canonical topology. The finite-place pairing is the
   inverse arithmetic Hilbert pairing, and the Steinberg coefficient
   hypothesis gives `WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal`.
   Applying `IsKPCharacterLift.spherical_spectrum_eq` now identifies the two
   spectra. Function extensionality gives the assertion outside $V$.
