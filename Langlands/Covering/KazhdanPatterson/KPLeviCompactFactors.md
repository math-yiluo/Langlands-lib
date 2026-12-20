# Compact factorizations for commuting actions

`FactorsForAction` means that $T=CB$ with $B$ in the bicommutant of the representation and $C$ in its commutant. For a family of mutually commuting norm preserving group actions on a complex Hilbert space, `HasCompactBlockTest.of_factors` derives `HasCompactBlockTest` from a single nonzero compact operator $T$ that factors separately for each action.

The proof uses only operator identities. Bounded intertwiners are closed under adjoint by unitarity, so the bicommutant is also closed under adjoint. Since the commutant and bicommutant commute, the factorization property passes to compositions and adjoints. Apply this to $T^*T$, a nonzero compact symmetric operator. Its bicommutant factors commute pairwise because the group actions commute. Indeed each group operator is bounded and commutes with the other action, hence with its bicommutant. A second application of the bicommutant condition gives the result.

This is an internal extension of the compact operator criterion in `KPLeviCompactCoefficients` to compact operators with no symmetry hypothesis.
