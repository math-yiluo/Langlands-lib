# The size of the parameter group

`TamagawaParameterCountStatement` gives the group calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.11, pp. 901–903, with the annihilator of VII.6.6, p. 848.
All groups below are abelian.

Let $Q_1\xrightarrow{q_1}Q\xrightarrow{\iota}H\to 1$ be exact and
let $q_2:Q_2\to Q$. Take a surjection $c:H\to E$ with kernel
$\iota(q_2(Q_2))$. In the application $H$ is
$H^0_{\rm ab}(\mathbb A_F/F;I^\star\backslash G)$ and
$E=E(I^\star,G;\mathbb A_F/F)$. The kernel condition uses the
cokernel convention of p. 901. The map (4) factors through the
surjection onto $Q_2$ followed by $\iota q_2$.

For the places $v$ outside $V$ take surjections $f_v:I_v\to J_v$.
These are the local maps (7) from integral abelianized cohomology of
$G_\sharp$ to that of $I^\star\backslash G$. The groups give the
products $Q_3=\prod_v I_v$ and $\prod_v J_v$. Let
$\pi:\prod_v J_v\to E_{\rm int}$ be surjective, corresponding to
the integral cokernel projection of p. 901. Assume that
$q_3:Q_3\to Q$ and $e_V:E_{\rm int}\to E$ satisfy the commutative
diagram identity
\[
 c\iota q_3(x)=e_V\pi\big((f_v(x_v))_v\big).
\]
The cohomology sequence and local surjectivities are the conclusions
of `TamagawaCohomologyStatement` under the cochain hypotheses there.

Write $N=q_1(Q_1)q_2(Q_2)$ and $Q_0=Nq_3(Q_3)$. Assume $Q_0$ has
finite index. The map $c\iota$ induces $Q/N\simeq E$, takes $q_3(Q_3)$
onto $\operatorname{Im}(e_V)$ and induces
$Q/Q_0\simeq E/\operatorname{Im}(e_V)$. Consequently
\[
 \big|\{p:Q\to\mathbb C^\times\text{ a character}\mid Q_0\subseteq\ker p\}\big|
 = |E/\operatorname{Im}(e_V)|.
\]
This is the count of $P_0$ in its annihilator description. In VII.6.6
$Q_0$ is also open, so every character in this set is continuous.
The statement uses the annihilator directly and assumes the exactness,
local surjectivities, commutation and finite index. It does not construct
the identification of the original parameters with the annihilator.
