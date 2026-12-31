# Singular roots on the compact Cartan of a full family

`CorootFamily.IsTransformedCartan` describes the result of replacing all
split coroot directions of a full family $F$ by the corresponding compact
directions $L_i$. An element of this compact Cartan has the form
$$Y=Z+\sum_j r_j L_j,$$
where $Z$ lies in the common kernel of the original real roots on the
initial Cartan. `exists_transformedCartan` uses the dimension formula in
`RealCartanInverseCayleyIteration`. Fullness makes the residual split
part zero, hence the resulting theta-stable Cartan is compact.

The compact vector $X$ of $F$ belongs to the common kernel.
`RealCartanInverseCayleyIterationRoots` supplies the noncompact imaginary
roots $\beta_i$ with $\beta_i(Y)=2r_i\sqrt{-1}$. In particular these
roots vanish on $X$, and taking $Y=L_j$ distinguishes them and their
negatives. `IsTransformedCartan.cover` uses `CayleySingularRoots` and
coverage on the original Cartan to conclude that every root vanishing
at $X$ is one of $\pm\beta_i$.

`IsTransformedCartan.reflection_apply` computes the root reflection as
$Y\mapsto Y-2r_iL_i$. In the normalized root plane, the bracket is
$T=L_i/2$, and $\operatorname{Im}\beta_i(T)=1$. The root plane formula
expresses $T$ as a scalar times the trace-dual coroot vector. The value
one determines the scaling in the reflection formula, giving the stated
change of sign.
