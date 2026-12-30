# Lifting chart points along an extension of structure group

`Langlands.Ngo.Hitchin.BunAlong.lifts` combines the infinitesimal
lifting of reductions in `BunReductionLiftingStatement` with the
smoothness of a presentation for `J`-bundles. Here `i : J → K` is a
smooth surjective homomorphism of smooth affine groups on a proper
smooth curve. The chart carries bundles `P` and `Q` connected by an
`i`-equivariant map `a`. The conclusion is `PresentationFiber.Lifts`
for `Q` against any test `K`-bundle on the spectrum of a ring, for any
square-zero quotient of that ring.

Write `q : S₀ → S` for the inclusion, `D` for the test bundle, and
`b₀ : S₀ → U` for the given chart map. Composing the restriction of `a`
with the given isomorphism `e₀ : b₀*Q ≅ q*D` supplies a reduction of
`q*D` to `b₀*P`. Lift the reduction to a `J`-bundle `R` with a map
`d` into `D`. The reduction lift includes an isomorphism from `b₀*P`
to `q*R` compatible with the maps into `D`. Apply
`PresentationFiber.lifts_of_presentation` to `P` and `R` to obtain
`b : S → U` and `e : b*P ≅ R` lifting these data.

`compare` applies `FppfTorsor.Along.compare` to extend `e` to an
isomorphism `b*Q ≅ D` compatible with the two reductions. The main
compatibility check is `compare_reduction`. By equivariance and the
universal property of the twist, two maps out of `b₀*Q` agree if they
agree after precomposition with the map from `b₀*P`. For this composite,
compare the two pullback projections to the base and to `D`. The first
agrees because the maps are over the same base. For the second,
`project_naturality` and `compare_pr` express the pseudofunctor's
composition comparison through the underlying scheme projections.
Compatibility of the lifted reduction and the restriction equation for
`e` then give equality with the composite using `e₀`. Thus the lifted
isomorphism restricts to the specified `e₀`.
