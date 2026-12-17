# Algebraic stacks on the big fppf site

`IsArtinStack F` expresses the three conditions of the Stacks Project,
Definition 94.12.1, Tag [026O](https://stacks.math.columbia.edu/tag/026O).
The source is `stacks-picard-stack-algebraicity-2026-11-01`, folder
SHA-256 `f152eeac350ef0fb061c6651f63b2a7cdeb5d175ad92aacbf99e5e9f6eb0b0e0`,
file `026O.html`,
SHA-256 `8e60db2577b43c057ed3e4c47e5aff3880957f042ab0ada6fe1a572e3151fafd`.
We use the pseudofunctor description of categories fibred in groupoids.
The scheme base `S` lies in universe `u`, and the fibre categories have
objects and morphisms in universe `u + 1`.

* `IsGroupoidStack F` requires all arrows in each fibre to be invertible
  and uses Mathlib's `IsStack` for descent on the big fppf site over `S`.
* Over a test scheme `T`, a pair `x, y` is a point of the product. Its
  fibre under the diagonal is described by the isomorphisms between their
  restrictions. Indeed a third object with isomorphisms to both determines
  such a comparison by inversion and composition, and each comparison
  has a canonical such span starting at the first object. `diagonalFiber`
  uses `presheafHom` since all arrows in a groupoid are invertible. The
  iterated slice equivalence makes this a presheaf on all schemes over
  `T.left`. `HasSpaceDiagonal` requires a natural isomorphism with an
  algebraic space on each of these slices.
* The morphism from a scheme `U` is specified by its object `ξ` over `U`.
  Its base changes along scheme points `η` are the presheaves
  `pointFiberPresheaf F ξ η` of `SchemeAtlas`, retaining the actual
  comparison isomorphism. `IsPresentation F P ξ` requires for each fibre
  an algebraic space model with an étale surjective scheme atlas whose
  composite to the test scheme is surjective and has property `P`.
  Smoothness and étaleness can be tested on such charts. The surjectivity
  condition on the composite expresses coverage of the test scheme.
  `HasAtlas` asks for a single such `U, ξ` working for all tests.
  `IsArtinStack` takes `P` to be smoothness.

`IsDeligneMumford` is the étale atlas variant of this definition. It
implies `IsArtinStack` by monotonicity of the chart condition and the
smoothness of étale morphisms. Neither definition imposes separation or
a finiteness condition on the diagonal.

The scheme criteria connect these definitions to `SchemeAtlas`.
`HasSchemeDiagonal.pointFiber` applies the scheme diagonal to the two
objects pulled back to the product of their bases. It uses
`pointFiberSchemeIso` to compose the representation there with the second
projection. The identity étale chart of a representing scheme gives the
algebraic space presentation for any `IsSmoothSurjectivePresentation`.
Together with `SchemeModel.spaceModel` this gives the sufficient criterion
`IsGroupoidStack.isArtinStack`.
