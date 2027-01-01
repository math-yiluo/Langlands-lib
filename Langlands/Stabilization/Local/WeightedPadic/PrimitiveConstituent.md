# Descending a constituent to the smaller Levi

`exists_intermediate` realizes the original Levi $M$ inside the measured Levi $L$ under the hypothesis $M\subset L$ on subgroup functors. Choose a cocharacter cutting out $M$ as its dynamic centralizer. Its range lies in $M$, so it factors through $L$. The parabolic pair of this lifted cocharacter in $L$ has Levi the inverse image of $M$ by `Dynamic.centralizer_eq_comap_of_mono`. Its ambient image is the intersection of $L$ and $M$, hence $M$ itself. Uniqueness of representatives gives the required isomorphism over the identity. Choose the unipotent radical of this parabolic to complete the datum.

A `Constituent` retains a summand of the intermediate induction and an isomorphism from the given representation to the full induction of that summand. With a discrete support satisfying `Confines`, `Intermediate.constituent` first splits the given injection into the semisimple discrete induction. Induction in stages transports this splitting. The endomorphism surjectivity in `Intermediate.full` then allows `FullAt.descend` to lift and split the corresponding idempotent.

Irreducibility passes down by reflection under normalized induction. Exponent temperedness passes to the subrepresentation, and pulling the invariant positive form back along its inclusion gives unitarizability. These arguments use only the ordinary representations.
