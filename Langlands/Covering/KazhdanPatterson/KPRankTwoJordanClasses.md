# Nonscalar singular classes in rank two

Over a field $K$, `jordanElement` is $J_a=aI_2\,n(1)$, where $a\in K^\times$ and $n(t)$ denotes the upper triangular shear of parameter $t$. `jordanClass` is its conjugacy class. The nonzero upper right entry excludes scalar classes. The Weyl discriminant vanishes, so `jordanClass_singular` excludes regular semisimplicity.

In characteristic zero these classes parametrize all the nonscalar singular classes without repetition. The trace $2a$ gives `jordanClass_injective`. To prove `exists_jordanClass`, first observe that a matrix $g$ with inseparable characteristic polynomial satisfies $4\det g=(\operatorname{tr} g)^2$. Indeed, writing $p$ for the characteristic polynomial, the identity $4p-(p')^2=4\det g-(\operatorname{tr} g)^2$ would otherwise certify coprimality. Thus $a=\operatorname{tr}(g)/2$ satisfies $a^2=\det g\ne 0$. A diagonal matrix satisfying these identities is scalar. For a nonscalar matrix choose a coordinate vector $e_i$ such that $ge_i$ has a nonzero component in the other coordinate. The columns $(g-aI_2)e_i$ and $a e_i$ form a basis. Direct multiplication using the trace and determinant identities shows that the matrix in this basis is $J_a$.

This elementary classification supplies a rational index for the remaining terms of `nonscalarSingularClasses` in the rank-two period decomposition.
