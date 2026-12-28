# Stable subtraction for the original group measures

`PinnedPositiveExpansion.identity` is a conditional comparison at a
strongly regular argument. It combines the normalizations of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§2.8, 4.4 and 5.3,
with the descent and subtraction of §§5.4 and 6.3.

`AuxiliaryArgument.PositiveLift` chooses the central translate by its
height. It compares the translated coefficients in the original
ordinary distribution with those of the lifted argument multiplied
by the central character. The single cell resolves the central
average, and the inverse character cancels this factor. Applying
`PinnedPositiveFamily.transferred` at the lift gives the raw group
term as its own multiplier times the ordinary compact Lie expression.

The main and auxiliary families have the same mass on the positive
subgroups of the original connected centralizers. Their largest
compact volumes and their covering multipliers may differ. At each
repeated lift `ProductLink` supplies the local product measure
comparisons, the charts of ordinary Lie classes and the bijections
of the recursive and Levi indices. These hypotheses include the
prime-to-residue-characteristic power inverses for the product maps.

The proof specializes the standard and paired Lie inputs using the
local models at each auxiliary argument. Distributing the multiplier
over the inner sums yields the raw expansion with the original group
normalization. `ProductLink.haar` identifies each proper term with
the distinguished term of its child. `stableLiftDescent` cancels the
proper terms using the reciprocal center indices. The root comparison
then gives `stable`. Reindexing through the main lift bijection preserves
the Levi and ambient indices. The main Lie specialization followed by
the original group transfer formula proves the asserted equality.

The model hypotheses include a common rank bound \(N\), the splitting
and lattice conditions, and the prescribed diagrams for both Lie
inputs. The proof takes \(p\) to be the actual residue characteristic
and requires \(p>2\), `WaldspurgerGood N p`, facet independence and
the two indicated sources for every model. It does not construct the
geometric data for an arbitrary regular family.
