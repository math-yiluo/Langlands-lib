# Weighted mass on a cycle of Frobenius factors

`Langlands.Ngo.Counting.WeilCycleCountStatement` gives the geometric
point calculation for the restriction of scalars in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 8.3.8, p. 153.
It also gives the resulting power of the residue cardinality used in
Lemma 8.5.7, pp. 158–160.

Write $d=n+1$. After choosing frames around the cycle, the Frobenius
actions on $P^d$ and $M^d$ shift the factors and apply $\sigma$ and
$\tau$ only on the return from the last factor to the first. The
projection $c:P\to B$ acts in each factor by `cycleProjection`.
The fixed kernel has the same `Nat.card` as the fixed kernel for
the return action. The twisted groupoid on the product is finite
exactly when the one for the return action is finite.

Given a shift-invariant character $\psi$ of $P^d$, restrict it to the
first factor, with the other entries equal to one. The resulting
$\chi$ is $\sigma$-invariant and $\psi(x)=\prod_i\chi(x_i)$. The two
weighted cardinalities agree whenever finite.

Suppose $E/k$ is an extension of finite fields of degree $d$ and the
return action has a `RootLineChart` over $E$. In the nonsplit case
assume that $\psi$ on the lift of the negative coroot in the first
factor is nontrivial. Then the product groupoid is finite and its
weighted count multiplied by the order of the fixed kernel is
$(\#k)^d$. The cycle coordinates and the chart on the residue field
factor are hypotheses. The statement leaves the geometric identification
of any particular local factors with those coordinates separate.
