# Orthogonal families of competitors for the global lift

In the finite-place argument of Flicker and Kazhdan, *Metaplectic correspondence*
(1986), §§18, 20 and 28, one needs to account for all competing discrete
subspaces with the given central character and local conditions. The results
below isolate the Hilbert space part of this requirement for the right regular
action on the automorphic quotient.

## The family and its span

`IsKPDiscreteFamily hν ε B F` means that the members of `F` are pairwise
orthogonal genuine irreducible closed invariant subspaces with property `B`,
and that their closed linear span contains every such subspace. `F` is a set
of subspaces. Distinct orthogonal copies of one representation may both belong
to it.

`exists_kpDiscreteFamily` assumes that `B` is preserved by unitary equivalence
from a genuine discrete subspace. Apply `exists_orthogonal_irreducible_family`
to the whole right regular action and retain the genuine members with `B`.
If a discarded summand had a nonzero inner product with a vector of an eligible
subspace, `exists_linearIsometryEquiv_of_inner_ne_zero` with the two identity
operators would give an intertwining isometry onto that summand. It transports
the kernel character, and the hypothesis transports `B`, contradicting the
exclusion. Subtracting the projection onto the retained closed span from an
eligible vector now gives a vector in the original closed span orthogonal to
every original summand. Hence the difference vanishes.

## Application to two auxiliary places

`IsKPL2UnitarilyEquivalent.centralAction` transports the prescribed scalar
action of the whole centre. `IsKPL2UnitarilyEquivalent.isotypic` extends the
isometry to the ambient space by first projecting onto the closed source and
then including the target. Postcomposition carries local intertwiners to
local intertwiners and preserves nonvanishing. The inverse image of the new
closed span under the extension is closed and contains the old intertwiner
images. Surjectivity on the target therefore gives the required density.

`exists_kpFixedCentreCompetitorFamily` uses both results with the same local
witnesses on equivalent subspaces. It gives a spanning family in the specified
central character for competitors elliptic at `a` and `b` and lifting at all
finite places outside `T ∪ {a, b}`. These are the competitor conditions of
`HasKPFixedCentreAuxiliaryTrace`. This construction allows an empty family.
It neither gives a trace identity nor forces the summands to lift at `a`.
