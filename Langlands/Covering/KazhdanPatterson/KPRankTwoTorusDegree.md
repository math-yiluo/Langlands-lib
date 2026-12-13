# The inducing representation on the rank-two covered torus

For the zero determinant twist, let the diagonal restriction of the cocycle be the
Kazhdan–Patterson pairing of a skew symbol whose left radical is the subgroup of
$n$th powers. Write $q_n=[F^\times:(F^\times)^n]$. In the local field assertions
$n$ is nonzero in $F$.

`rankTwo_torus_center` identifies the centre of the torus preimage with the
inverse image of the pairs of $n$th powers. Indeed the radical test at one
coordinate asks that the *other* coordinate lie in the radical of the symbol.
Conversely coordinatewise powers have central lifts. Surjectivity of the torus
coordinates now gives central index $q_n^2$.

For `P : KPPrincipalSeriesCharacter σ D ε`, `rankTwo_torus_finrank` identifies the
smooth inducing space with the coinduction of its character from the maximal
commutative subgroup. The subgroup is Lagrangian, so its index squared is the
central index, and its index is the dimension $q_n$.

`P.rankTwoParameter` specializes `kpCoordinatePowerCharacter` to the restriction
of the inducing character to the centre. This is the ordinary pair obtained by
evaluating on the distinguished lifts of diagonal powers supported at one
coordinate. Continuity of the power section gives open kernels by the
nonarchimedean character lemma. Each parameter is trivial on $\mu_n$ because
that section sends these inputs to the identity. Multiplying the two sections
recovers the section at the full diagonal power. Thus `rankTwo_torus_trace`
computes the trace there as
$q_n\,\chi_0(d_0)\chi_1(d_1)$, by the scalar action of the centre.
These are consequences of the torus commutator and Heisenberg induction results
used to compute characters of principal series.
