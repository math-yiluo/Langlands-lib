# Extracting a local character from a full product

`kpInsertedOperator` integrates a local Hecke corner against the restriction of the global representation to a single place of a restricted product, followed by the given homomorphism to the global group.

Suppose a full central average has a product formula with the local factor `kpFullLevel` at $i$, and $T$ integrates its cutoff representative. `HasKPTestProduct.level_unit` proves that the corner identity acts as the identity on the image of $T$, by applying `level_action` to the normalized subgroup indicator itself. `level_commute` proves that the entire corner commutes with $T$. For a bi-invariant test $a$, form the left translate average and replace the factor at $i$ by the central average of $a$. The right insertion theorem applies to that same product. The two formulas for the action therefore agree, and the bounded operator $T$ passes through the local integral. This derivation uses two-sided Haar measures on the global and local groups.

Let $S$ integrate the cutoff representative of any test with this replacement and the same global central character and central Haar measure. Assume that $T$ is trace class, the global representation is isometric with continuous orbits, the required central subgroup acts trivially, and occurrences of an irreducible admissible local representation $\rho$ separate bounded operators. `HasKPTestProduct.level_trace` gives trace class for $S$ and
\[
 \operatorname{Tr}(S)=\Theta_\rho(a)\,\mathrm{kpLevelWeight}(\rho^J,T).
\]
Indeed `level_action` identifies $S$ with the inserted operator composed with $T$. The unit and commutation identities allow `kpCornerOperator_trace` to extract the local distribution character. This is a one-place spectral calculation and assumes the product formulas and the initial trace-class property.
