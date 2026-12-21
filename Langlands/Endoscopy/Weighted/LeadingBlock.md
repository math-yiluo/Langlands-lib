# From one position to the localization identity

`LeadingBlockStatement` isolates the calculation following (13) in Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1806–1809. The face expansion of the ambient weight and the parabolic terms in (14)–(17), together with §5.4, motivate treating all contributions at one position as a single block.

## Per-position assertion

Assume the prime and rank bounds and the two inherited models with paired leading inputs of `LeadingLocalizationStatement`. The original test position is admissible with a finite grade at the chosen depth. Use full compact models with common residual action. Fix aligned leading centralizers with common transport, paired orbit transporters, paired changes of ambient charts and the Weyl comparison of `LeadingCentralizerStatement`. Both metrics come from the invariant metric in the common coordinates, and both special bases are admissible at depth zero.

Take any common position admissible in the changed ambient charts and the centralizer charts at the original depth, with a finite centralizer grade. Fix corresponding full compact models there, representatives carrying the original position there across the chart changes, and a common complex function $\psi$ on the centralizer grade. Assume product integrability as in `Aligned.PositionIntegrable` on each side.

The assertion gives one `LeadingBlock` evaluating to the respective `Aligned.positionValue` in each field. Thus the centralizer term and all proper Levi corrections use common tests and coefficients. The input to this calculation already has the translated test $\psi$ and the ambient weight. Its outside coefficient in (13) is handled separately.

## Finite assembly

`LeadingBlock.scale` multiplies every coefficient by the same real scalar, leaving all tests and positions unchanged. `Inherited.Centralized.Evaluates.scale` proves the corresponding formula for evaluation. The proof copies the local Levi data with the updated coefficients and distributes multiplication over the centralizer term and the finite sum of corrections.

`leadingLocalization_of_pieces` proves `LeadingLocalizationStatement` assuming `LeadingCentralizerStatement`, `LeadingPiecesStatement` and `LeadingBlockStatement`. It first chooses the aligned centralizers and the position expansions. At each index it applies the per-position assertion and chooses one block for both fields. The multiplier for the block is the lost-root discriminant factor divided by the first field's centralizer fixer mass. Equality of the two masses gives the second field's formula with that same multiplier. The two sums then supply the two required `Expands` witnesses, including when the index set is empty.
