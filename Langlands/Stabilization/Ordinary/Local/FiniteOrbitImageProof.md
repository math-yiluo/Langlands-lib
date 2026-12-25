# Counting generators by removing open orbits

`finiteOrbitImage` proves a spanning bound by strong induction on the finite set $R$, allowing the closed set, target vector space and map to vary. For empty $X$ the map is zero. Otherwise `baireOrbitPatch` gives a point $x\in X$ with a relative neighbourhood in a compact subgroup patch modulo the central image. The theorem `openOrbitImage` supplies a closed complement $Y$ in $X$ of the full orbit of $x$, and a vector $w$ such that $q(f)\in\mathbf Cw$ for every test vanishing on $Y$.

Choose $r\in R$ representing $x$. The set $Y$ is invariant and the representatives remaining after erasing $r$ cover $Y$, since every point represented by $r$ is in the orbit of $x$. Compose $q$ with the quotient by $\mathbf Cw$. The resulting invariant map kills tests vanishing on $Y$, so induction puts its image in the span of at most $|R|-1$ vectors. Choose lifts of those vectors and adjoin $w$. The span of the lifted family and $w$ contains $q(f)$ for each $f$, since the difference from an element of that span belongs to the quotient kernel. This works also for $w=0$.

Finally the inclusion of the range into a finite span proves finite dimensionality. Monotonicity of dimension and the bound by the cardinality of the spanning set give the inequality.
