# Holomorphy and nonvanishing through block refinement

This proves `RefinementHolomorphyStatement`, the refinement step of
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), Proposition I.10,
p. 639. For each coarse block permutation `σ`, specialize the refined
holomorphy hypothesis at `refinedPermutation B S σ`. Apply
`refinedIntertwiningAtPoint` to `σ` and this specialized hypothesis. The
pointwise comparison gives coarse holomorphy and intertwines all certified
values by isomorphisms on the source and target induced representations. If a
coarse value were zero, surjectivity of the source isomorphism would force the
corresponding refined value to be zero.
This contradicts refined nonvanishing and proves the assertion for every
coarse permutation.
