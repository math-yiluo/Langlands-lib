# Simultaneous fixed-vector trace relations with equivariant endomorphisms

For two compact open levels $I \le K$ of a topological group $G$ and a finite family of smooth admissible complex representations $V_j$ with equivariant endomorphisms $u_j$, `EquivariantFixedTraceStatement` asks for one finite set $S$ of irreducible admissible objects. For every choice of labels $t_d$ in $G$ and finitely supported complex coefficients $a_d$, the relations

$$\dim \pi^K = \sum_d a_d\operatorname{tr}(D_I(t_d)\mid\pi^I)\qquad(\pi\in S)$$

must imply, simultaneously for every $j$ in the given finite index set,

$$\operatorname{tr}(u_j\mid V_j^K) = \sum_d a_d\operatorname{tr}(D_I(t_d)\circ (u_j)_I\mid V_j^I).$$

Here $(u_j)_I$ is `fixedVectorsMap` at the subgroup of $I$. The operator $D_I(t_d)$ uses the raw `LevelHecke.heckeOperator` convention of `Langlands.Shimura.LevelHecke`. It sends $x$ to the sum of $\rho(k t_d)x$ over $k$ modulo $I\cap t_d I t_d^{-1}$ in $I$. There is no volume or index factor. The statement imposes no condition on the $K$-fixed space of a competitor. It does not assert existence of the coefficients.

This internal reduction combines the extension principle of `Langlands.Covering.KazhdanPatterson.KPFixedLevelInduction` with the naturality `LevelHecke.fixedVectorsMap_heckeOperator` and `PositiveTraceForms.trace_eq_add_of_exact` in `Langlands.LinearAlgebra.PositiveTraceForms`. It is formulated for arbitrary compact open levels so it applies to $\mathrm{GL}_{r+1}(L)$ at the singleton Levi congruence level inside the spherical level. There the competitor type is definitionally `Correspondence.AutomorphicObject L r.succPNat` with carrier universe zero by `Langlands.Correspondence.AutomorphicRelations`. The finite family can include different endomorphisms of the same representation. No finite length of the representations or diagonalizability of the endomorphisms is assumed.
