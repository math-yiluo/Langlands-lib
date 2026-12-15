# Two logarithmic steps with irrational ratio

For a finite place $v$ of a number field, `heightLogStep v` is the natural logarithm of the residue cardinality of the canonical $p$-adic field at $v$. `heightLogStep_eq` identifies this with $\log N(v)$ by `CompletionPadic.topologicalData_eq_canonicalTopologicalData` and `HeckeEulerProduct.residueCardinality_eq`.

`irrational_heightLogStep_ratio` proves that $\log N(v)/\log N(w)$ is irrational whenever the integer $N(w)$ does not belong to the prime ideal $v$. Indeed a rational value would be positive. Writing it as $m/d$ and applying injectivity of the logarithm on the positive reals gives $N(v)^d=N(w)^m$. The left side lies in $v$ by `Ideal.absNorm_mem` and $d>0$. Primality forces $N(w)\in v$, a contradiction.

`exists_irrational_heightLogSteps` works under any cofinite condition on places. Choose $w$ satisfying the condition. Only finitely many prime ideals contain the nonzero integer $N(w)$ by `finite_natCast_mem_asIdeal`. Infinitude of the finite places allows us to choose $v$ outside this additional finite set while still meeting the condition. The resulting two steps can be used in the real translation equations.
