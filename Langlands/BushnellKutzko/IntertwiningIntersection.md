# Group intersections from a relative double-coset identity

The subgroup argument applies the form of C. J. Bushnell and P. C. Kutzko,
*The admissible dual of GL(N) via compact open subgroups*, Annals of
Mathematics Studies 129 (1993), (1.6.1), printed p. 47 (PDF p. 59), to the
converse in (5.2.2)(ii), printed p. 175 (PDF p. 187). The retained source
`bushnell-kutzko-1993-admissible-dual-gln` has SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.

`exists_factors_on_conjugate_intersection` starts with a group whose
members factor as `u v` with `u ∈ U` and `v ∈ N`, where `U ≤ B` and `N ≤ L`.
Let `y ∈ B`. For `x = u v` and `y x y⁻¹ = u' v'` in the group, the element
`u'⁻¹ y u = v' y v⁻¹` lies in `B ∩ L y L`. The double-coset premise writes
it as `w' y w` with `w'` and `w` in `B ∩ L`, which is contained in both
`U` and `N`. Then `x = (u w⁻¹)(w v)`, and its two adjusted factors and
their conjugates belong to `U` and `N`, respectively.

`characterSelfIntertwining_of_factors` applies that kind of factorization
when a character is trivial on `N` and intertwined on `U`. Evaluating the
character on both factorizations reduces equality on the intersection to
equality on the first factor.
