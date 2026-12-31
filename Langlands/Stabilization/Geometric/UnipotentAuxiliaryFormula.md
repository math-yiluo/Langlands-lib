# Transport of normalized factors under an auxiliary projection

Arthur, *A stable trace formula I*, §4, (4.1)–(4.4), relates absolute
factors to relative factors at a rational base point. The change of
embedding in §6, pp. 82–83, introduces an inverse character on the
finer target. This module gives a construction with the interfaces
`TransferSetup.ProductFormula` and `TransferData.Normalization` for a
chosen weighted pullback.

`pullData` retains the ordinary orbital integrals of the original setup
and takes stable orbital integrals and representatives from the finer
setup, with the original source levels. It uses the union of the two
exceptional sets. On a matching pair $x$ the new absolute factor is
$u_v(x)\Delta_v(\pi x)$ by `value_pullData`, where $\pi$ projects the
pair and $u_v$ evaluates the pullback character at the target.

`pullFormula` uses the projected global pairing, the relative factor
multiplied by $u_v(x)/u_v(y)$, and the canonical factor multiplied by
$u_v(x)$. Cancellation gives the cocycle and canonical comparison.
Finite multiplicative support follows from `finite_multiplier` and the
original support conditions. If the product of the multipliers equals
one at every base point, the two multiplier products in the global
relative formula cancel.

`pull_normalization` assumes normalization at the projection of the
chosen base point. The local comparisons follow by multiplication.
For the ramified identity, take the product at the finer base point,
use the product of the multipliers and the original normalization, and
divide out the canonical product on the complement of the ramified set.

`Cocenter.auxiliaryFormula` and `auxiliary_normalization` apply this
construction to the weighted map of attached quasi-split auxiliaries.
Here `finprod_baseWeight` supplies the hypothesis on all base points.
The results require strong regularity for the projection, the analytic
and integral data of the pullback, a compatible central map and a
normalized pairing model. They specify the transported factors without
identifying them with an independently chosen system of factors.
