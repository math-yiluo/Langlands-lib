# The chamber comparison from evaluations at the identity

`MainDiagram.ChamberEvaluationStatement` is a derived criterion for the
common unnormalized integral and the two normalizations in Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7 and
Theorem 6.5.1, Step 3 (pp. 115–116).

`ChamberAtOne` uses four equivariant identifications of the section spaces
at a fixed parameter. An embedding $j$ of the maximal inducing module into
the inner normalized induction is given. On each side of the diagram the
image inclusion is tested only at $1\in G$, where its value is required to
be $j(f(1))(1)$ in the identified models. Take a measure $\mu_N$ on the
maximal radical. The other two tests are smooth weak integral identities
on that same radical. For the maximal and refined maps $A$ and $B$, in
the given models, they read
$$
 a^{-1}(Af)(1)=\int_N f(w^{-1}u)\,d\mu_N(u),\qquad
 b^{-1}(Bf_0)(1)=\int_N f_0(w^{-1}u)\,d\mu_N(u).
$$
The tests include absolute convergence for every smooth dual functional
of the respective inducing representation.

For nonzero $a,b$ these data give `ChamberModels` with the two quotient
measures pushed forward from $\mu_N$. For the family version take a Haar
measure $\mu_N$, a compact diagram with bottom left Levi equal to the
refined Levi, and assume the latter is closed. Assume cleared values on
the compact subgroup for both maps. Use the maximal and refined
multipliers of `StarFactors` with the same self-dual field measure,
quadratic term and inversion data at $w$. On a nonempty open set the
identity tests are needed only where both multipliers are nonzero. Then
there is a lift on the bottom left parabolic model with representative
$w$, and `IntegralLine` holds for the two indicated multipliers. The
criterion leaves the field normalization of $\mu_N$ and the existence of
the chamber and cleared values as inputs to the application.
