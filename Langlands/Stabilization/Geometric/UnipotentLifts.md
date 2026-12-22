# Projecting rational orbital measures onto the unipotent range

Arthur, *A stable trace formula. I. General expansions*, §1 (1.4), pp. 18–19,
compares an orbital measure with the distribution chosen for its class.
The definitions here keep this scalar in the passage from rational terms to
coefficients with fixed central character in §2 (2.6)–(2.8), pp. 29–33.

For each label $b$ in a type $B$, `DistributionBasis.UnipotentLifts` records a
`Descent.RationalOrbit` with representative $x_b$ and associated orbital class
$c_b$. Its basis label $e_b = D.\mathrm{orbital}(c_b)$ must belong to
$D.\Gamma_{\mathrm{unip}}$. This condition is on the class after central
projection. The representative itself may carry a central factor. Different
labels may represent the same class.

The lift at the specified places is in the height domain. We give it a nonzero
right invariant regular Borel measure on the left quotient by its centralizer.
`realizes` requires the orbit identity, integrability for every test and the
normalization
$$
O_b(f)=q_b D(e_b,f), \qquad q_b\in\mathbb C^\times.
$$
Thus `coord` at $\gamma$ is $q_b$ when $e_b=\gamma$ and zero elsewhere.
`coord_apply` evaluates the finite-support sum of these coordinates against
the basis distributions. Only $e_b$ contributes, and the displayed identity
gives the orbital integral.

For finite $B$, `ProjectsAt` asks that $a_{\mathrm{ell}}(\gamma)$ equal the
sum of the coordinates weighted by the raw coefficients $a(b)$.
`projectsAt_iff` expands the conditional and rewrites the sum as
$\sum_{b\,\colon\, e_b=\gamma} a(b)q_b$. This is a condition at one index.
Neither exhaustiveness of the family nor an expansion of a given elliptic
coefficient is inferred from the measures alone.

For $V\subseteq S$, `CoefficientCase.Enlargement.SplitLifts` also specifies
an original orbital class $c_b^V$ and a bounded class $k_b$ at the added
places. The field `factors` requires that their `productClass` be $c_b$.
This allows the product index in the enlarged basis to be matched with the
projected rational terms. It imposes no splitting identity on the measures
or on weighted orbital integrals.
