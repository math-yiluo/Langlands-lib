# Pullback comparisons for framed torsors

The rigidification of the Picard stack in Ngô, *Le lemme fondamental pour les
algèbres de Lie* (2010), §4.5.6, motivates the following compatibility needed for
descent. Its general form is a consequence of the pullback construction.

`MarkedTests B S` gives a group scheme on `S`, a functor `L` from schemes over
`B` to schemes over `S`, and a map from the underlying scheme of each `T` to
that of `L(T)`, natural in `T`. The underlying pseudofunctor `F` classifies
torsors on these `L(T)`. An object of `Framed T` also chooses a lift of the
mark to the torsor. `Preserves` says that an arrow between underlying objects
carries the first lift to the second.

For `g ≫ a = r`, `compare_projection` computes the composite of the comparison
from iterated to direct pullback with projection to the initial torsor. It is
the composite of the two projections, by the comparison formula for the
classifying pseudofunctor after reindexing. Hence both candidate lifts project
to the initial frame precomposed with the underlying map of `r`. The pullback
property identifies the lifts, proving `preserves_compare`. The inverse also
preserves frames by cancellation. Finally `preserves_pullHom` composes the
inverse comparison, restriction of the given frame-preserving arrow and the
forward comparison. This proves compatibility with the restriction on overlap
arrows used by Mathlib's descent data.
