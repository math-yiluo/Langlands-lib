# Extracting one scalar from the restricted sum

`Langlands.Endoscopy.Tempered.restrictedComparison` proves
`Langlands.Endoscopy.Tempered.RestrictedComparisonStatement`. The module imports only the
statement module and Mathlib; the argument is finite linear algebra over $\mathbb C$ and
uses no stabilization, no local intertwining relation and no packet structure. The
statement, its notation and its sources are on the page
`RestrictedComparisonStatement.md`; below, as there, $A_{v,x}$ and $B_{v,x}$ are the
operator and stable values of the local pair at the place $v$ for the component $x$, $u$
is the distinguished place, $S$ the finite set of retained places and $H_x$ is `arch x`.

## Separation of the components (`isolate`)

The private lemma `isolate` assumes `Summed`, `Factors` and the linear independence of the
$H_y$. Fix a distinguished source test $f$, targets $g_y$ matching $f$ for every component
$y$, auxiliary tests $p_v$ and targets $q_{v,y}$ matching $p_v$ for every $v\in S$ and
every $y$. Put

$$
c_y = B_{u,y}(g_y)\prod_{v\in S}B_{v,y}(q_{v,y}) - A_{u,y}(f)\prod_{v\in S}A_{v,y}(p_v).
$$

For each archimedean test $t$, `Factors` supplies a global test $z$ at which, for every
$y$, the endoscopic and operator terms are the two products times $H_y(t)$. Hence
$E_y(z)-R_y(z)=c_y\,H_y(t)$, and `Summed` gives $\sum_y c_y H_y(t)=0$. As $t$ is
arbitrary, $\sum_y c_y H_y=0$ as functions on the archimedean tests, and
`Fintype.linearIndependent_iff` gives $c_y=0$ for every $y$. So for each component the
two finite products agree.

## The scalar for one component

Fix $x$. By hypothesis choose $p_v$ with $A_{v,x}(p_v)\ne0$ for every $v\in S$, and by the
second clause of `Transfers` choose targets $q_{v,y}$ matching $p_v$ for every $v$ and
every component $y$. Write

$$
P=\prod_{v\in S}A_{v,x}(p_v),\qquad Q=\prod_{v\in S}B_{v,x}(q_{v,x}).
$$

Then $P\ne0$ because each factor is nonzero (`Finset.prod_ne_zero_iff`).

Let $(f,g)$ be a matching pair at $u$ for the component $x$. The first clause of
`Transfers` gives targets $r_y$ matching $f$ for every component $y$; replacing $r_x$ by $g$
(`Function.update`) yields a family matching $f$ at every component whose entry at $x$ is
$g$. Applying `isolate` to it and reading off the component $x$ gives

$$
B_{u,x}(g)\,Q = A_{u,x}(f)\,P.
$$

Call this identity $(*)$.

By hypothesis some $f_0$ has $A_{u,x}(f_0)\ne0$; choose a target $g_0$ matching it. If $Q$
were $0$, then $(*)$ for $(f_0,g_0)$ would give $A_{u,x}(f_0)P=0$, which contradicts
$A_{u,x}(f_0)\ne0$ and $P\ne0$. Hence $Q\ne0$.

The scalar is $e=P/Q$, which is nonzero. For every matching pair $(f,g)$, cancelling $Q$
in $(*)$ gives $B_{u,x}(g)=e\,A_{u,x}(f)$, which is the conclusion of the statement. The
scalar depends only on the fixed choices $p_v$ and $q_{v,x}$, not on the pair $(f,g)$.
Nonvanishing at the retained places is used only for the component $x$; for the other
components only the existence of transfers enters.
