# Contracting groups and coordinate root tests

`contracting` transports the rational points of a dynamic unipotent subgroup along
the given isomorphism of rational points. A cocharacter presenting the Borel and
its negative give the positive and opposite subgroups. Conjugation corresponds to
the transported lattice action by `lattice_action` and functoriality of contraction.
Their trivial intersection follows from the dynamic opposite intersection theorem.

For the root groups used in the intertwining integral of Casselman (1980), §3,
pp. 397–399, `intersection_le` tests containment of the intersection of the positive
radical and a second contracting subgroup in a third one. It specializes
`unipotent_neg_inf_unipotent_le` to the generic Borel cocharacter. Its centralizer
is the split torus centralizer, hence lies in every centralizer needed for this test.
Each actual positive relative root has the same signs as an indexed root since
either the root or its double occurs in the coordinates.

For a dominant wall point, positivity already implies positivity on the Borel
cocharacter, by applying the preceding sign comparison to a negative root's
opposite. The dynamic root-sign inclusion theorem gives `wall_le`. The reversed
inclusion of parabolics and normality of the contracting group inside its
parabolic give `wall_conj`. These are internal geometric consequences of the
Library's dynamic subgroup results.
