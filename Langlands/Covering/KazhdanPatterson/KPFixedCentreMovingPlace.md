# Varying the extra regular place in a common spectrum

In the setting of Flicker and Kazhdan, *Metaplectic correspondence* (1986), §§19–20 and §28, one needs to pass from comparisons with regular tests at an additional place to a result concerning all finite places. The following argument uses one indexing family throughout. It allows the regular place to depend on the free set and uses only the total number of exponents for representations already matching at that place.

## Assumptions

In `HasKPMovingRegularComparison` the index `none` is the source. The predicate $L(v,i)$ means that member $i$ matches the source at $v$. Fix a finite auxiliary set $B$. For each finite free set $T$ disjoint from $B$, choose an extra place $w$ outside both. Assume a uniform bound on the sizes of the Jacquet multisets at this place. The source size must be positive, and any member matching at $w$ must have this same size. The bound and the multisets may depend on $T$.

Require a regular product comparison selecting the source and only members matching at the auxiliary places. The intended selection also fixes the types outside $T$, $B$ and $w$. Formally this latter restriction enters through the coverage condition. For every member matching outside these sets and missed by the selection, there must be a regular product comparison with the same extra-place data selecting that member and killing the source. Different missed members may use different tests. These are assumptions on trace identities, including convergence, for every tuple of free tests.

## Deduction

Assume irreducibility and that equivalence to the source implies a match away from $B$. In `at_free_set` take a member matching outside $T$ and $B$. It has the full positive source weight at $w$. If missed by the source selection, its detecting comparison would have zero total weight and a strictly positive term, contradicting `HasKPWeightedRow.recover`. Thus it is selected, giving the matches on $B$. The same recovery theorem gives equivalence to the source on $T$. Since this member has full weight, `unique_of_full_weight` rules out a second such member.

In `single`, assume each member matches at almost every place. The comparison for the empty free set supplies an initial member. Put its exceptional places outside $B$ into the free set and apply `at_free_set`. This proves a match everywhere. For any competitor repeat the uniqueness argument with its own exceptional places outside $B$. The first member now matches outside every free set, so both indices coincide.

This deduction does not construct the regular comparisons. In particular it requires coverage even of auxiliary types differing from the source.
