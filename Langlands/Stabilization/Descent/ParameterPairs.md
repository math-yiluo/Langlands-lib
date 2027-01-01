# Pairs and their stable quotients

`ParameterPairsStatement` states existence of a `Comparison M` for every
`Model A D` over a number field. The chart, frame and twisted inner form
are the same on both sides. This is an internal comparison of the conventions
for MW, *Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1
(1)–(4), pp. 749–750, with the origin of VII.1.2, pp. 751–752.

## Before normalization

The equivalence `pair` keeps the torus parameter and the cocycle pointwise.
The Weyl value in `StableParameters.Pair` is a subgroup element. Its image
in the ambient automorphism group is the value in `MW.Raw`. Conjugation by
the linear Galois action in `Model.gal_apply` accounts for the two cocycle
formulas. Since a Weyl element fixes the projected central translation
$[z(σ)]$, the action on the coinvariant torus satisfies

$$
  (ω(σ)σ)(m)=[z(σ)]\,ω(σ)(\mathrm{base}(σ)(m)).
$$

Here `base` includes the inverse translation and $m$ is arbitrary. At the
parameter itself this identifies the two fixed point equations. For a
positive parameter and **every** geometric representative of its torus
coordinate, `based` requires `BasedAction`. In particular each lift carrying
the induced Borel and transporting the point to its central translate acts
by Galois transport followed by conjugation on the neutral centralizer.
The same operation on torus representatives induces the displayed linear
action. These conclusions need no rational point above the parameter.

## Passing to classes

`carries` compares exact Weyl transport, including `Intertwines`. The
`cosets` formula compares the pointwise corrections **on the left** at a
fixed parameter. By `Model.central_iff` they are measured by the neutral
centralizer at any lift. Combining the two kinds of transport gives precisely
`Related`, with the correction at the target of the Weyl transport.

On positive representatives MW VII.1.1 (4) identifies `ConjugateModulo`
with conjugacy. The forward formula `phi_mk` takes their descent classes.
For any raw pair, `phi_inv` gives the inverse by choosing its positive
representative in the same cosets as in (3). Such a representative exists
uniquely by `mwParameters`. Thus `phi` compares the two full quotients,
including parameters with empty rational fibre. This file states the
comparison and leaves its proof separate.
