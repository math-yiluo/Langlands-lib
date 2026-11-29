# Étale gluing of maps to the geometric action realization

Throughout, `S` is a connected locally noetherian scheme, `s` is a point of
`S` with values in an algebraically closed field, `hs` is a witness that the
fibre at `s` of every finite étale cover of `S` is finite, and `R` is a
`DiscreteActionRealization` of an action of the étale fundamental group
`FundamentalGroup s hs` on a type `X`.

`glueTestMaps` takes a family of étale maps `b j : W j ⟶ S` from locally
noetherian schemes whose images cover `S`, with a map over `S` from each
`W j` into the realizing scheme `R.over`. The overlap hypothesis concerns two
indices `i`, `j` and two maps `a : Spec Ω' ⟶ W i` and `c : Spec Ω' ⟶ W j`
from the spectrum of one algebraically closed field with the same composite
to `S`. It requires equality of the two actual composites from `Spec Ω'` to
`R.over`. The output is a section of `R.over` over `S` whose restriction to
every `W j` is the given map.

Equality of two maps into `R.over` from a connected locally noetherian test
is detected by evaluation at one geometric point, through the injective
fixed-element comparison `testHomEquiv`. The evaluation uses finiteness of
the fibres at that geometric point, from `geometricFiberFinite`, and a path
from the fibre functor at `s` to the fibre functor at its image, from
`geometricPathExists`. A pairwise fibre product of the covering schemes is
étale over a locally noetherian scheme and hence locally noetherian. The
overlap hypothesis at a geometric point of each connected component gives
agreement on that component, and hence on the whole fibre product. The
effective epimorphism property of the étale covering family then produces
the section with the prescribed restrictions.

`baseFixedElement` evaluates a section of `R.over` over `S` at the reference
point `s`, with the identity path. Its value is fixed by the fundamental
group because the fundamental group map of the identity is the identity.
`baseFixedElement_val` takes any other field-valued point `t` of `S` with a
finite-fibre witness `ht` and an isomorphism `p` from the fibre functor at
`s` to the fibre functor at `t`. The same section evaluated at `t` along `p`
gives the same element of `X`. This follows from naturality of `p` on the
map from the identity cover to the unique finite étale summand through which
the section factors.
