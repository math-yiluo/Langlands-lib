# Swan conductors under isomorphisms of valued fields

`Langlands.Henniart.Laumon.ladicSwan_eq_of_semilinear` compares the Swan conductor of a
finite-dimensional representation of a group `H` computed through `f : H → Gal(Ω/K)` and
through its composite with the conjugation isomorphism `Gal(Ω/K) ≃ Gal(Ω′/K′)`. The underlying
field isomorphism `K ≃ K′` preserves the valuation relation and the closure isomorphism
`Ω ≃ Ω′` extends it.

The ramification filtration in Serre, *Local Fields*, IV §§1 and 3, is preserved by transport
of the valuation. The Lean proof uses `SemilinearTransport` to identify the images of wild
inertia, the upper ramification groups and their closed right limits under conjugation. Since
conjugation is injective, these subgroups have the same preimages in `H` under the two maps.
The equality follows from `ladicSwan_eq_of_comap_eq` applied to the preimages in Laumon's slope
summands (Laumon 1987, (2.1.2.4)–(2.1.2.5)).
