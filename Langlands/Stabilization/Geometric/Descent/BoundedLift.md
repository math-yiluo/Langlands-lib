# Bounded rational lifts through a central quotient

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 11–13,
uses a quotient class and an outside level condition in (1.4). The following
criterion isolates the arithmetic needed to choose a rational representative
upstairs that is bounded outside $S$.

Let $q:G\to Q$ be a central quotient with induced torus $i:Z\to G$ as in
`CentralQuotient`. Fix $s\in G(F)$ and an adelic conjugator $g$ upstairs,
equal to the identity at almost all places. Suppose that for $v\notin S$,
$$
y_v=g_vs_vg_v^{-1},\qquad q(y_v)\in q(K_v).
$$
A family $z_v\in Z(F_v)$ satisfies `CorrectsOutside` if $i(z_v)y_v\in K_v$
for every $v\notin S$. Such corrections exist. Choose $k\in K_v$ with
$q(k)=q(y_v)$ and lift $k y_v^{-1}$ through $i$ by exactness on the kernel.
If $y_v\in K_v$, take $z_v=1$. Since $g_v=1$ almost everywhere, this gives
a finitely supported family whenever $s_v\in K_v$ almost everywhere
(`exists_correction`).

Assume $S$ contains the infinite places and $K$ is hyperspecial outside $S$.
For **any** correcting family, `rationalOutside_iff` proves the equivalence
$$
\begin{aligned}
&\exists a\in Z(F)\quad \forall v\notin S,\quad i(a_v)i(z_v)^{-1}\in K_v\\
&\qquad\Longleftrightarrow\quad
\exists x\in G(F),\quad q(x)=q(s),\quad x\text{ bounded outside }S.
\end{aligned}
$$
Indeed, $i(a_v)i(z_v)^{-1}$ is the ratio of the conjugate of $i(a)s$
to the corrected element $i(z_v)y_v$, by centrality. Membership of the
ratio in $K_v$ is equivalent to membership of that conjugate. This implies
boundedness by pulling the compact subgroup back by conjugation. Conversely,
write a bounded lift as $i(a)s$ using `same_section`. The quotient test
`conjugatesOutside_iff` for bounded sections brings its conjugate into $K_v$.

Finally `exists_boundedLift_of_weight_ne_zero` uses surjectivity on rational
points and the finite-support conjugator from `levelLifts_nonempty`.
It assumes triviality of the outside classes and almost-everywhere integrality
of every rational section. Under `InducedClassNumberStatement`,
`eventually_exists_boundedLift` applies `eventually_trivialOutsideClasses`
to obtain one threshold for $S$ valid for every such level family and every
quotient point with nonzero invariant weight.
