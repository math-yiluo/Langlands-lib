# Partner moves at tame positions

The proof uses `pairedMove_of_translated_fixed` in `FacetPairedMoveReduction`.
It suffices to find a Galois-fixed point in the second field whenever the
translated reduction fibre is Galois-stable and the translating point is
fixed over the tame field. The theorem `OriginFibre.tameParameters_left`
provides tame parameters on the translate. Apply `TameParameters.exists_fixed`
with the second field's tame grading and the given stability to get a fixed
point. This is `OriginFibre.translatedFibre_fixed`.

The reduction keeps the given first rational move. It chooses a central
correction to the target shift, then compares reductions under the corrected
Galois actions to prove stability of the translate with that same reduction
in the second field. Descent of the fixed point supplies the partner move.
The two shifted sections have equal reductions, so the inverse leading
terms agree simultaneously for all depths with denominator prime to the
residue characteristic. This is the conclusion of `FacetPairedMoveStatement`.
