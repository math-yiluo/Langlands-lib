# A local presentation from the common diagram

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, the local calculation for one twist uses its own ambient
centralizer. The refined classes in the smaller Levi have a common index
set. `CommonTwists.Attached.CoverMap.presentation` implements this
specialization of `TwistPresentation` for the data of `CommonChart`.

`LevelData` records the compact subgroup and the character restrictions
on the original connected centralizers, the unit subgroup and the image
of the simply connected cover. `level` proves the two further conditions
in `TwistLevel`. An element of the unit subgroup carries the transported
origin to the base point, so its inverse exhibits membership in the
hyperspecial coset. The range of the composite Levi embedding is the
image of its range under the ambient isomorphism. `AmbientTwist.group`
and the image condition on the rational Levi identify this with the
original Levi.

The construction uses the standard charts for the orbit measures and
`StandardChart.jordan` for both subgroup inclusions at each point.
`CoverMap.alignment` identifies the index of a pair consisting of an
ordinary class and a covering class with that pair itself. Thus the
comparison uses a factor function on `Refined.Index` directly. The
exponential decomposition, the arrangement and cover cells, the
integral evaluation for normalized orbit pairs and the refined transfer
factor comparison are inputs to this construction.
