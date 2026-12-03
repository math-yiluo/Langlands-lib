# Functorial comparisons of actions on morphisms

These identities concern the actions `v ↦ c ≫ Lτ.map v ≫ t` on morphisms,
where `c` acts on the source by comparison with pullback and `t` identifies
the pulled-back target with the target. They express the formal part of the
change of coefficients for stalk cohomology.

`transport_comp_map_comp` shows that `v ↦ ε ≫ T.map v ≫ k` is equivariant
when the two comparison squares for `ε` and `k` commute. It applies
naturality of the isomorphism between `T` followed by pullback and pullback
followed by `T`. `unit_comp_map_comp` builds the square for `ε` from
composition coherence at the source pullbacks and naturality in the map
of sources. `transport_map_comp_eq` builds the square for `k` by pasting
the two composition coherences for the point and the special fibre, the
naturality squares for the equality transport, and the equivariance square
at the target. Its proof rewrites each factor of the composite in this order.

`shift_inv_comp_commShift_comp_map` and `unit_comp_map_map_eq` transport
endomorphism identities along shift and pullback comparisons using naturality.
`comp_map_comp_comp_eq` applies such an identity to precomposition in a map
of Hom groups. `comp_comp_eq_of_comp_eq` composes a coefficient comparison
with a morphism that is already equivariant. These are formal consequences
of functoriality and associativity of composition.
