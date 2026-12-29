# Integral directions separating the root weights

`separatingDirection` proves `SeparatingDirectionStatement`. It constructs a direction
whose zero roots in the chart are exactly the roots where the positions agree.
The argument uses the root datum of the chart and the finite image of its transport.
The extra normalization hypothesis in the statement is unnecessary here.

Subtract the position equations and clear denominators on the character lattice
using `SpecialTame.exists_int_multiple`. The shifts cancel, so the resulting integral
form has invariant values on the roots. In chart coordinates it corresponds by
perfect pairing to a coweight $\nu$.

Choose the base of the coweight face from `RootDatumCoweightFace` and use the
linear form `faceHeight` on the root span. It sends a simple root to zero if
it vanishes on $\nu$ and to one otherwise. The results of `RootDatumFaceHeight`
give vanishing on all zero roots and positivity on all positive roots for $\nu$.
Negating roots takes care of negative values. In either sign of a root's simple
expansion, deleting the terms supported on the zero roots can only decrease
absolute height. Hence by `Ngo.natAbs_height_add_one_le_coxeterBound` the absolute
face height is at most $B$, the Coxeter bound minus one. The good prime hypothesis
gives $3B<p$ by `ContractedAdNilpotence.three_mul_coxeterBound_lt`.

For the Weyl group $W$, the map $x\mapsto |W|x-\sum_{w\in W}w x$ lands in the
root span and acts there by $|W|$, using `DiagramCentersProof.weyl_sub_mem` and
`DiagramCentersProof.norm_kills_span`. Composing face height with this map gives
an integral form on the full lattice. A lattice symmetry permuting the roots
and preserving their values on $\nu$ can only increase this form on simple roots.
The same inequality follows on every root positive on $\nu$ by its nonnegative
simple expansion. Applying it also to the inverse gives equality. Zero and
negative roots follow from vanishing and negation. This proves invariance on
roots without choosing a transport-invariant base.

Transfer the form back through the chart and sum it over the finite character
image $H$ supplied by `weightImageStatement`. The sum is invariant on all
characters. Its root values are the face heights multiplied by $|H||W|$.
Both factors are prime to $p$ by `not_dvd_card_of_lattice` and the rank bound.
Any two distinct weights, including the toral zero, therefore differ by this
factor times a nonzero integer of absolute value at most $2B<p$. This gives
`SeparatesWeights` and preserves nonvanishing on every displaced root.
