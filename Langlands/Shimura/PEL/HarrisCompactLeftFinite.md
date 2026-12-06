# Left compact finiteness on the Harris norm-one group

`normOneTestFunction` restricts a Harris test function to the group \(G_1\) of points of multiplier absolute value one. Continuity follows from `continuous_of_isSmoothReal`, and compact support is the `compact` field of `TestFunction`.

The finiteness result follows from the orbit-span definition of `IsLeftCompactFinite` and the pullback definition of `harrisNormOneCompact`. Linear restriction of functions to \(G_1\) sends the finite-dimensional orbit span to a finite-dimensional space. Every left translate by `harrisNormOneCompact` belongs to this image because it is the restriction of the left translate by the same element of the archimedean centralizer. Forgetting continuity therefore gives an injective linear map from the continuous translate span into that finite-dimensional image.
