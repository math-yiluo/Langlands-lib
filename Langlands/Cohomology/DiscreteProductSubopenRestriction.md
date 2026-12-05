# Restriction of a replicated sheaf to an open inside one copy

`Langlands.Cohomology.DiscreteProductSubopenRestriction` continues
`Langlands.Cohomology.DiscreteProductModuleSheaf`. As there, `e : X ≃ₜ I × Y` is
a homeomorphism onto the product of a finite discrete space `I` and a space `Y`,
`F` is a sheaf of `R`-modules on `Y`, and `replicatedSheaf e R F` is the sheaf on
`X` that is `F` on every copy of `Y`. The module treats an open `O` of `X` that
lies in a single copy `copyOpen e j`.

## Main declarations

- `subopenComponentHomeomorph e j O hO`: for `hO : O ≤ copyOpen e j`, the open
  `productComponentOpen e O j` of `Y` (the points `y` with `e.symm (j, y) ∈ O`,
  from `Langlands.Topology.DiscreteProductCoverOpens`) is homeomorphic to `O`,
  by `y ↦ e.symm (j, y)` with inverse `x ↦ (e x).2`.
- `replicatedSheafSubopenRestrictionIso e R F j O hO`: the restriction of the
  replicated sheaf to `O` (`OpenDerivedEvaluation.restrict O R`) is isomorphic to
  the pushforward, along this homeomorphism, of the restriction of `F` to
  `productComponentOpen e O j`.

## Proof

For an open `V` of `O`, `replicatedSheafSectionsIso` writes the sections of the
replicated sheaf over the image of `V` in `X` as the product over `i : I` of the
sections of `F` over the opens induced in the copies. For `i ≠ j` the induced
open is empty, because the image of `V` lies in `copyOpen e j`, so those factors
are zero modules; projection to the `j`-th factor is therefore a linear
equivalence. The open induced in the `j`-th copy is the image in `Y` of the
preimage of `V` under the homeomorphism, so these projections are the
components of the stated isomorphism. Naturality in `V` follows from
`replicatedSheafSectionsIso_restrict`, and the isomorphism of presheaves lifts to
sheaves because the forgetful functor from sheaves is fully faithful.
