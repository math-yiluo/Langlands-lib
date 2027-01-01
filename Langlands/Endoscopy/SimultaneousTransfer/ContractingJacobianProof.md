# Averaging for a contracting automorphism

`contractingJacobian` proves `ContractingJacobianStatement`. It uses the
conjugacy result `ParabolicChart.jacobian_of_map` after a measure calculation
at a single representative.

## The Haar identity on a compact open subgroup

Let $H$ be a locally compact, second countable Hausdorff group with its
Borel sets and a left Haar measure $\mu$. Let $A$ be a topological group
automorphism of $H$ with $A^n u\to1$ for every $u$. Fix a compact open
subgroup $V$ such that $A(V)\subseteq V$. Right translation by $v\in V$
pushes $\mu$ to another left Haar measure. The preimage of $V$ under this
translation is $V$ itself. Since $0<\mu(V)<\infty$, the proportionality
factor is one (`compact_right`).
Consequently the restriction of $\mu$ to $V$ is invariant under both left
and right translations by members of $V$.

For any real compactly supported continuous $f$, set

$$
J(x)=\int_V f(u^{-1}xA(u))\,d\mu(u).
$$

For $x\in V$, the substitution $u=xv$ gives $J(x)=J(A(x))$ because
$(xv)^{-1}xA(xv)=v^{-1}A(x)A(v)$. The integral
is continuous in $x$ by compactness. Iteration and contraction give
$J(x)=J(1)$ on $V$. Integrating over $x\in V$ and reversing the order of
integration on the compact product $V\times V$ now gives the following
identity, since $x\mapsto u^{-1}xA(u)$ preserves restricted Haar measure
for each $u\in V$.

$$
\mu(V) J(1)=\mu(V)\int_V f(x)\,d\mu(x).
$$

Cancelling $\mu(V)$ gives equality of the integrals against all these
test functions. They determine the two finite Borel measures, proving
that the Lang map $L(u)=u^{-1}A(u)$ preserves $\mu|_V$ (`map_lang_level`).

## Exhaustion and the Levi orbit

The compact open subgroups $W_n=A^{-n}(V)$ are increasing and each is
mapped into itself by $A$. They cover $H$ because each sequence $A^n u$
eventually enters $V$. Thus `compact_right` applies to every element of
$H$ at some level, proving right invariance of $\mu$. For a Borel set
$S$, apply `map_lang_level` to each $W_n$ and take increasing limits in
$\mu(L^{-1}(S)\cap W_n)=\mu(S\cap W_n)$. This gives $L_*\mu=\mu$ and
completes `map_lang_of_contraction`.

The radical $U$ is a closed subgroup of the ambient group, so the result
applies with $A=\mathrm{ad}_U(p)$ and the chart measure $\mu$. Its
commutator $c_p(u)=A^{-1}(u^{-1})u$ satisfies $A\circ c_p=L$. By the
chart identity $A_*\mu=r(p)^{-2}\mu$, both $(c_p)_*\mu$ and $r(p)^2\mu$
push forward under $A$ to $\mu$. Pushing back by $A^{-1}$ identifies them.
The chart takes the inverse of the pushforward scalar as its Jacobian
parameter. Positivity of $r(p)$ and `ParabolicChart.jacobian_of_map`
give the parameter $r(p)^{-2}$ and the same half modulus $r(p)$ along the
full Levi orbit.
