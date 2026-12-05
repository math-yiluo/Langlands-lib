# Smoothness of the reduced closed subscheme

`reducedSubmanifoldSmooth` proves `ReducedSubmanifoldSmoothStatement`. It establishes smoothness
of the reduced subscheme on a closed set whose complex points form the image of an embedded
compact complex submanifold. In Serre's *Géométrie algébrique et géométrie analytique*, §6,
Proposition 3 identifies the completed algebraic and analytic local rings. Proposition 4
identifies the holomorphic vanishing ideal with the extension of the algebraic vanishing
ideal. Together they give the smoothness consequence by comparing the completed quotient
local rings. [Serre, §6, printed pp. 9–11](https://www.numdam.org/item/AIF_1956__6__1_0.pdf#page=10)

The proof first isolates the connected component through each complex point of the submanifold.
There are finitely many components because the manifold is compact and locally connected.
The connected-component closure theorem, with algebraic dependence supplied by
`exists_relation_of_isClosed`, excludes the chosen point from the Zariski closures of all other
components. A standard smooth affine neighborhood can then be shrunk to a principal open in the
complement of their union.

In that affine neighborhood the ideal of the reduced subscheme consists of the sections vanishing
on the image of the chosen component. The affine smoothness theorem supplies a standard smooth
principal open of the quotient of relative dimension equal to the dimension of the submanifold.
The affine quotient chart realizes this open as an open subscheme of the reduced subscheme.
The range of the closed immersion is `C` by `ReducedSubscheme.range_subschemeι_vanishingIdeal`.
Every closed point of the subscheme therefore arises from a point of the submanifold, and each
point of the subscheme specializes to a closed point. Hence these open charts cover the subscheme,
and smoothness of the prescribed relative dimension follows by locality at the source.
