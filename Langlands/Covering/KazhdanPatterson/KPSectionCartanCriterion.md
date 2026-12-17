# Spectral replacement implies spherical orbital transfer

`HasKPSectionTraceReplacement` fixes one family of auxiliary tests and two families at the distinguished place. The hypothesis is the comparison of compatible operator traces for every strict combination at each complex power index $2k+1$. The conclusion asks for an assembly with the Cartan pair at index one, with compatible operator traces satisfying the same equality. These indices represent $2k+2$ and $2$ convolution factors respectively.

`KPSectionTraceReplacementStatement` specializes this implication to `sectionPlaceLinear` and `sectionPlaceCover`. It quantifies over the local data for the tame spherical problem, a compatible realization at a finite place of a totally complex number field, Haar measures for the complex factors and split averaging, and an auxiliary family at a rational point with regular elliptic power.

## Geometric implication

`kpSectionCompactCartanMatch_of_traceReplacement` chooses the number field and the compatible cover by `kpCompletionWithRoots` and `exists_kpSectionPlaceEquiv`. The diagonal formula for the Steinberg cocycle and tameness give the hypotheses for the strict combinations in `sectionFamily_match`. The place equivalence transports their matching into the adelic coordinates. Hence `KPSectionAuxiliaries.Assembled.compare` proves the required trace equality for every strict combination at every indicated power.

The assumed replacement now supplies the comparison at the convolution square for every auxiliary family. The scalar roots lie in the spherical compact subgroup because their powers are integral units. Left invariance of the ordinary double coset indicator thus gives `kpSectionLinearCartanTest_scalar`. Applying `KPSectionPlaceEquiv.match_of_powerTraceComparison` recovers the compact Cartan orbital identity on the regular-power locus, in particular on the requested determinant class.

`kpSphericalOrbitalTransfer_of_traceReplacement` finishes the conditional implication by the reduction from the full fixed-central-character identity to compact Cartan tests. The spectral replacement statement is an explicit hypothesis of both theorems.
