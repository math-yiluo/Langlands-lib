# Restriction and split projections of relative cohomology

`RelativePairHom` records maps of the group and the Lie algebra that carry the
stabilizer Lie subalgebra into the target stabilizer algebra and intertwine the
adjoint actions. For actions on a common coefficient space which agree under
these maps, `cohomologyPullback` precomposes an alternating cochain with the Lie
map in every argument. The subalgebra and adjoint conditions preserve the
vanishing and equivariance conditions on cochains. Preservation of the Lie
bracket and agreement of the coefficient actions commute with each term of
the Chevalley–Eilenberg differential. The construction thus descends from
cocycles to cohomology.

`cohomologyEquivOfSplitProjection` applies to an inclusion and a projection of
relative pairs with compatible coefficient actions. On the smaller Lie
algebra the composite is the identity. On the larger algebra it changes each
argument by a vector in the stabilizer Lie subalgebra. An alternating relative
cochain has the same value after these changes by multilinearity and its
vanishing condition. The two pullbacks are then inverse on the cocycle
representatives and on their cohomology classes.

The construction follows from the complex of relative cochains
`HarishChandraPair.cochains` described in Knapp–Vogan (1995), (2.127a). The split
case applies to removing a split central factor contained in the stabilizer
when the tensor coefficient action on that factor is trivial.
