# Exact diagonal for minimal standard expansions

`StandardExpansion.unitary` gives automorphy and the unitary normalized
constant term condition for an imaginary specialization of a standard
scattering expansion with minimal source. The compact is maximal and the
closed matrix realization has positive size. Automorphy follows from
`standardEisensteinFamily_isAutomorphicFunctionOn`. For the exponent
condition one identifies the two restrictions to the split torus and uses
`exists_isRegularParameter_of_coroot_lt` to find a nonempty open standard
chamber beyond any prescribed regularity threshold. The family therefore
satisfies `RegularExpansion`, and the result for individual continuations
passes to the family by meromorphic uniqueness.

`ExactDiagonal` specifies the diagonal Maass–Selberg formula above a fixed
truncation radius and away from the zero parameter. Its three terms are the
linear term, the difference of first derivatives divided by $i$, and the
paired oscillatory pole.

`exists_exactDiagonal` upgrades `CompactDiagonal` to `ExactDiagonal` for
pairs of these families on the coroot path. It assumes positive torus
compatibility for the compact and a positive truncation direction. The
threshold obtained from `exists_imaginaryExpansion` works for every pair and
every nonzero parameter. The imaginary polynomial exponential expansion of
the truncated inner product and the compact estimate imply exact equality
by `CompactDiagonal.exact_of_imaginary`. The formula makes no assertion
about evaluation of the pole at zero.
