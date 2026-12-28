# Ordinary comparison at a general parameter

`InductionInterval.OrdinaryComparison` isolates the inputs to the local test argument of Mœglin–Waldspurger, volume 1, II.1.7, pp. 201–202. Use the interval notation of `InducedDescent`. The chain of groups is $M\subseteq L\subseteq R\subseteq G$, with indices $\top,m,r,\bot$ respectively. Fix an ambient test class $x$. The source point is $p$, and $q_i$ are points of $L$. The source parameter $z$ maps to a central element $b$ of $L$, which also represents each parameter $t_i$. Put $u(a)=j_{M,R}(a p)$ and $v_i=j_{L,R}(b q_i)$, using the specified torus map for $a$.

The comparison requires the following data.

* A compatible embedding of $L$ in $R$ and a normalized constant term from $R$ to $L$. For every $i$, $u(z)$ belongs to the topological closure of the rational orbit of $v_i$. This is an explicit geometric hypothesis on the chosen representatives.
* A single invariant row $J$ on $R$ and measured point generators $P_y$. In a neighborhood of $u(z)$, $J(P_y,x)=P_y(h)$ for some test class $h$ of $R$. This is the local conclusion used from II.1.7(4). The two weighted rows at the translated points are given by $s(a)J(P_{u(a)},x)$ and $d_i J(P_{v_i},x)$, respectively, with scalars allowing for different choices of measures.
* The ordinary orbital descent formulas with the same scalars. For an actual test $f$ on $R$, take its normalized constant term $g$ on $L$ and that of $g$ on $M$, denoted by $k$. Then $d_iP_{v_i}(f)$ evaluates the point distribution at $q_i$ on $g(b\,\cdot)$. Along the source directions sufficiently near $z$, $s(a)P_{u(a)}(f)$ evaluates the point distribution at $p$ on $k(a\,\cdot)$.

The neighborhood in the last assertion may depend on the tests. These inputs do not require a simultaneous test on $L$ or convergence of weighted rows. Coefficient specialization is treated separately in `InductionCorrectionStatement`.
