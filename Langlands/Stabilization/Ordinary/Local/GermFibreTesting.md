# Testing linear conditions on individual semisimple fibres

Let $P$ be a system of `ClopenTests` with Hausdorff zero-dimensional parameter space $T$. Take arbitrary subsets $C,\Omega\subseteq T$. The filter `equisingularNear` requires support near $C$ and in $\Omega$. Let $Z$ be a submodule of the distribution space. For instance, equality of two linear maps on a distribution is the condition that it belong to the kernel of their difference.

`GermFibreTestingStatement` gives the equivalence of two conditions.

* Every sufficiently near distribution with the prescribed support belongs to $Z$.
* For each $c\in C$ there is a neighbourhood of $c$ such that, for every $a$ in that neighbourhood belonging to $\Omega$, the whole space `P.supported {a}` lies in $Z$. This space consists of distributions killing the classes of raw tests vanishing on the fibre.

For a stable target over a nonarchimedean local field of characteristic zero with `StableFibres` the second assertion of the statement uses `P.over a` in place of the raw support condition. This is the stable geometric space over the semisimple fibre at $a$. In particular the neighbourhood works simultaneously for all distributions over that value. No finiteness hypothesis on $C$ is necessary.

The motivation is the reduction by linearity to one stable class in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.8.5, p. 421, following the support choice in II.2.6, p. 269, (5). This gives a support criterion for comparing the individual terms contributing to the germ in Arthur, *A stable trace formula III*, §3, pp. 30–31, (3.3). It does not assert the descent identity on a single fibre.
