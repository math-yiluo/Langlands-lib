# Global transfer from matching restricted trace summands

`HasGlobalTransfer` is the global transfer of one cuspidal realization `S` with
presentation `P` to the unit group `D` of a central division algebra over a number
field, with division places `v ≠ w`. It has the form of the conclusion of
`HarrisClozelSupercuspidalGlobalJLStatement`, for any such algebra and places. It
asks for a closed irreducible subrepresentation `T` of the canonical quotient `L²` of
`D` such that:

- at every finite place `p` some irreducible admissible representation `τ_p` of
  `D(E_p)` embeds injectively and equivariantly into `T`;
- at `v` and `w` this `τ_p` is a division local transfer of the local component of
  `P` (`IsDivisionLocalTransfer`);
- at every other finite place it is a split local transfer (`IsSplitLocalTransfer`);
- the band completion of `S` and `T` have a common archimedean constituent
  (`IsInfiniteTransfer`).

`transfer_of_spectralMatch` proves `HasGlobalTransfer` from these inputs:

- a restricted trace summand `a` of an irreducible division summand `Q`;
- a restricted trace summand `g` of the matrix summand `R`, where `R` is the
  canonical closure of the cusp forms of `S`;
- the identification of the band completion with that closure
  (`HasCanonicalRealizationCompletion`);
- local equivalences between `P` and the local factors of `g` at every finite place;
- the completed Jacquet–Langlands pairs at `v` and `w`;
- the matching of every finite local factor of `a` with the corresponding
  `matchingLocalRepresentation`;
- unitary equivalence of the charted archimedean representations of `a` and `g`.

The proof takes `T` to be the subrepresentation underlying `Q`, and `τ_p` to be the
local factor of `a` at `p`. Each local occurrence of `a` gives an injective
intertwining map into `T` (`exists_localIntertwiningMap_of_range_le`), because the
local factor is irreducible. At `v` and `w`, `matchingLocalRepresentation_left` and
`matchingLocalRepresentation_right` identify the local factor with the representation
of the Jacquet–Langlands pair, so `isDivisionLocalTransfer_of_equiv` applies. At the
other places, `matchingLocalRepresentation_split` identifies it with the matrix factor
through the splitting chart of the trace datum, so `isSplitLocalTransfer_of_equiv`
applies. The archimedean representation of `g` occurs isometrically in `R`. Its
equivalent for `a` occurs in `Q`
(`chartedInfiniteOccurrence_of_unitarilyEquivalent`). The band-completion
identification then gives `IsInfiniteTransfer`
(`isInfiniteTransfer_of_canonicalConstituent`).
