# Transport and sign of a selected restricted root

The signed permutation in the comparison of Mœglin–Waldspurger I.6.3(13)
can be read on the cocharacter lattice. `selectedRoot_back` proves that
precomposing a selected root with the action of the restriction of $σ$
gives the root at `selectedBack` with a minus sign exactly in the
inversion case.

Indeed, precomposition by the action on cocharacters corresponds to
moving an embedding by $σ^{-1}$. On the support, returning to the gauge
when necessary composes the embedding with the root-field involution,
which negates the root. On the complement, `outsideRoot` is defined on
both signs. It commutes with transport and is negated by opposition,
using the same involution in the symmetric case and the change of copy
in the asymmetric case. Returning to a positive representative thus
has the claimed effect in both summands.

For a chart preserving restrictions, if the gauges follow a positivity
predicate as in `DiagramSelectedRoot`, `selectedRoot_inverts` identifies
the inversion condition with failure of positivity after precomposition.
