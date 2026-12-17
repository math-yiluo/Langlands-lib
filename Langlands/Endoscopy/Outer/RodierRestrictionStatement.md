# Restriction of Whittaker functionals to compact isotypic spaces

Let $G$ be a topological group, $U$ a subgroup and $\chi$ a complex
character of $U$ with open kernel. Fix compact open subgroups $K_n$,
characters $\eta_n$ of $K_n$ with open kernel and elements $t_n$ of $G$.
Write $H_n=t_n K_n t_n^{-1}$ and denote by $\lambda_n$ the transported
character, so $\lambda_n(t_n k t_n^{-1})=\eta_n(k)$.

`Langlands.Endoscopy.Outer.RodierFiltration` requires an increasing
exhaustion $P_n$ of $U$ by compact open subgroups of $U$ and decreasing
subgroups $B_n$ of $G$ eventually contained in every neighborhood of $1$.
At all sufficiently large indices it requires both of the following.

* $H_n=P_n B_n$ with $\lambda_n(ub)=\chi(u)$ for $u\in P_n$ and
  $b\in B_n$.
* Each $u\in P_{n+1}\setminus P_n$ fails to intertwine $\lambda_n$.
  Explicitly, some $h,h'\in H_n$ satisfy $hu=uh'$ and
  $\lambda_n(h)\ne\lambda_n(h')$.

For a smooth complex representation $\pi$ on $V$, let $S_n$ be the
$\eta_n$-isotypic space of $K_n$. Assume the space of Whittaker functionals
$\operatorname{Hom}_U(V,\chi)$ is finite dimensional, possibly zero.
`Langlands.Endoscopy.Outer.RodierRestrictionStatement` asserts under the
preceding hypotheses that for all sufficiently large $n$ the map

$$
  \operatorname{Hom}_U(V,\chi)\longrightarrow S_n^*,\qquad
  \ell\longmapsto \big(v\mapsto \ell(\pi(t_n)v)\big)
$$

is bijective. All duals are algebraic. In particular the identification is
by a specified map, which matters for comparing the actions of an involution.
The threshold can depend on the representation.

The criterion isolates the compact averaging argument. On vectors fixed by
$B_n$, the twisted average over $H_n$ equals that over $P_n$. Indeed the two
twisted orbits coincide. On $\pi(t_n)S_n$, averaging at the next level is
injective because projecting back kills every twisted translate by
$P_{n+1}\setminus P_n$ and fixes the original vector. Iteration gives
injectivity into twisted coinvariants, since each relation is eventually
killed by averaging. Contraction and smoothness allow every vector to be
represented at all sufficiently large levels modulo the relations. Finite
dimensionality allows a common level for the whole quotient. This file
states the criterion and does not prove it or construct a filtration.

The formulation draws on F. Rodier, *Modèle de Whittaker et caractères de
représentations*, §§III–IV, Lemmas 2–5, Proposition 4 and its corollaries,
pp. 155–160 (`rodier-whittaker-caracteres-1975-pdf`, SHA-256
`4a0a00a9becfb877bfbbdbc21da40b7caa11ea23be2cdda0edf8d4970b407298`).
Rodier imposes a bound on residual characteristic in §IV. Compare S. Varma,
*On a result of Moeglin and Waldspurger in residual characteristic 2*,
proofs of Lemmas 8 and 9, especially equation (28), PDF pp. 19–20
(`varma-moeglin-waldspurger-residual-two-2014-pdf`, SHA-256
`eba23ba3bf76fecbb0741aafa2c49bdd18c47e0da416b63e2eb983d560993475`).
The use of consecutive levels and the comparison of characters on
intersections are motivated by that argument. The explicit separation
condition here is an independent sufficient hypothesis. In particular
applying this statement in residual characteristic two still requires
checking it for the chosen subgroups and characters.
