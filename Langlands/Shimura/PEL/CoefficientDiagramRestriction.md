# Restriction maps on diagrams of coefficients

Let \(I\) be an indexing category. At each level \(j\), let
\(F_j : A_j \to B_j\), \(L_j : B_j \to C_j\), and \(G_j : C_j \to D\)
be functors, and write \(H_j = F_j \mathbin{\gg} L_j\). Here \(\gg\)
denotes composition in the order of application.

For two levels, take functors \(s : A_0 \to A_1\) and \(t : C_0 \to C_1\)
and natural transformations
\[
\delta : G_0 \longrightarrow t \mathbin{\gg} G_1,\qquad
r : H_0 \mathbin{\gg} t \longrightarrow s \mathbin{\gg} H_1.
\]
For diagrams \(M : I \to A_0\) and \(N : I \to A_1\), a map
\(\alpha : M \mathbin{\gg} s \to N\) then induces
`CoefficientDiagramRestriction.map`, a natural transformation from
\(M \mathbin{\gg} H_0 \mathbin{\gg} G_0\) to
\(N \mathbin{\gg} H_1 \mathbin{\gg} G_1\). Its component at \(i\) is
\[
\delta_{H_0(M_i)} \mathbin{\gg}
G_1\bigl(r_{M_i} \mathbin{\gg} H_1(\alpha_i)\bigr).
\]
The definition is the composite of the corresponding whiskered natural
transformations.

`map_id` takes two copies of the same level and comparisons \(u : s \to 1\)
and \(v : t \to 1\). It assumes that \(r_P\) followed by \(H_0(u_P)\) equals
\(v_{H_0(P)}\), and that \(\delta\) followed by the image of \(v\) under \(G_0\)
is the identity. With \(\alpha\) the whiskering of \(u\) by \(M\), the proof
applies these two equalities to each component.

`map_comp` takes two successive restrictions with functors \((s,t)\) and
\((s',t')\), and a restriction along their composite with functors
\((s_0,t_0)\). The comparison transformations are
\(u : s \mathbin{\gg} s' \to s_0\) and \(v : t \mathbin{\gg} t' \to t_0\).
The coefficient comparison at each \(P\) satisfies
\[
t'(r_P) \mathbin{\gg} r'_{s(P)} \mathbin{\gg} H_2(u_P)
= v_{H_0(P)} \mathbin{\gg} (r_0)_P.
\]
The output comparisons satisfy
\(\delta_Q \mathbin{\gg} \delta'_{t(Q)} \mathbin{\gg} G_2(v_Q) = (\delta_0)_Q\).
For the diagram maps \(\alpha,\beta,\gamma\), the hypothesis is
\(s'(\alpha_i) \mathbin{\gg} \beta_i = u_{M_i} \mathbin{\gg} \gamma_i\)
from their equality as natural transformations.

The composition proof uses naturality of the second coefficient
comparison to put the diagram maps together, then applies
`Functor.map_comp` and the diagram map equality. The coefficient
comparison law gives the composite coefficient map preceded by \(v\).
Naturality of the second output comparison and `Functor.map_comp` bring
that \(v\) into the output comparison law, giving the component of the
map for the composite restriction.
