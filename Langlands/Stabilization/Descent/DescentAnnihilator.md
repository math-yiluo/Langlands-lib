# The opposite annihilator and the finite dual group

`DescentAnnihilatorStatement` isolates the topological and finite character
arguments of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.6.6, pp. 848–849. The intended subgroup $H$ of the
commutative topological group $Q$ is $Q_0$, the join of the three images
in `DescentDiagram.imageGroup`.

## Topological inputs

Model the source of (1) on p. 848 by a restricted product of commutative
topological groups $T_i$ with open subgroups $O_i$. The index type is the
place family, with decidable equality. Use a homomorphism $\tau$ into $Q$
such that a subgroup of $Q$ is open if its inverse image is open. This
sufficient topology hypothesis records the use of the topology of relative
hypercohomology on p. 848.

At each place in a finite exceptional set $S$, assume that the image under
$\tau$ of the single-coordinate copy of an open subgroup $K_i$ lies in $H$.
Away from $S$, require the image of the whole product of the $O_i$, with
identity entries in $S$, to lie in $H$. This last condition concerns the
integral **product**. In the application the third factor is a product of
integral groups, and the surjections to the integral levels in VII.6.5
are used together away from finitely many places.

Assume also that some compact subset of $Q$ meets every coset modulo $H$.
This is the consequence of the decomposition on p. 849 that is needed
here. In that decomposition the compact kernel supplies representatives
because the section of the other factor takes its values in $Q_0$.

## Conclusions

The subgroup $H$ is open, closed and of finite index. In fact the local
inclusions give a neighborhood of the identity inside the inverse image,
and the discrete quotient is covered by the image of a compact set.

Let $P$ be identified as a group with the continuous complex characters
of $Q$, and assume that $P_0$ consists precisely of the parameters trivial
on $H$, the first annihilator condition as in `DescentParametersStatement`.
Then there is a unique group isomorphism
$$
 P_0\longrightarrow\operatorname{Hom}(Q/H,\mathbb C^\times),\qquad
 z\longmapsto\bigl([x]\mapsto\mathrm{dual}(z)(x)\bigr).
$$
Consequently $|P_0|=[Q:H]$ and $H$ is the annihilator of $P_0$ in $Q$.
The count and separation of points use finite abelian group duality. This
statement assumes the indicated arithmetic and duality inputs and does
not construct the cohomological maps.
