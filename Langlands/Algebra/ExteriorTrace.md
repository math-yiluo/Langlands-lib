# Dual exterior bases for a top-degree trace

Let $V$ have a basis $b$ over a field $F$ indexed by a finite linearly
ordered set $I$, and put $n=|I|$. Let $A$ be a $\mathbb Z$-graded
$F$-algebra with pieces $H_i$ and an algebra isomorphism
$e:\bigwedge_F V\simeq A$. Write $B_s$ for the image of the ordered
exterior monomial of a subset $s\subseteq I$. Assume $B_s\in H_{|s|}$.

Suppose $\operatorname{tr}:A\to F$ is linear, takes some nonzero value,
and vanishes on every $H_i$ for $i\ne n$.
`Langlands.Algebra.ExteriorTraceStatement` asserts that
$\operatorname{tr}(B_I)\ne0$ and that $A$ admits a basis $D$ with
$$
D_s\in H_{n-|s|},\qquad
\operatorname{tr}(D_s x)=(B^{-1}x)_s
$$
where the right side denotes the $s$-coordinate in the basis $B$.
The dual element multiplies on the left. The family $D_{\{i\}}$ is the
image in $A$ of a basis of $H_{n-1}$ indexed by $I$. This includes $n=0$,
when that family is empty.

This algebraic lemma is motivated by Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.4.1–7.4.3, pp. 117–118. In a proper group fibre
with an exterior presentation of cohomology on degree-one classes and
$n=2d$, the singleton duals have cohomological degree $2d-1$. This is the
degree entering the Tate module after inserting the twist $(d)$. The
statement isolates the coefficient calculation for the trace pairing.
