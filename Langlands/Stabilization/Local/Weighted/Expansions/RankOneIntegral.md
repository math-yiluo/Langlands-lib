# Restriction on the common radical

Mœglin–Waldspurger, vol. 1, III.2.4, pp. 331–332, use the fact that the
unnormalized rank-one operators in the proof of (5) integrate inside the
derived group, hence inside the smaller group. `RankOneIntegralStatement`
gives the comparison in function models once the common integration
subgroup $U$ and measure $du$ are identified.

Write $i:G\to H$ and $m:M\to N$ for the maps on the two groups and on
the inducing Levi groups, respectively. Let $\tau$ be the larger
inducing action and $\epsilon_j$ an intertwiner from its restriction to
the smooth action $\sigma_j$. Assume every functional smooth for
$\tau\circ m$ is smooth for $\tau$. This is the inclusion used from the
smooth dual comparison of `TemperedFibreStatement`. The smaller Levi
group is locally compact, Hausdorff and totally disconnected.

The maps $F_z,f_{j,z}$ realize input vectors as sections. The maps
$T_z,t_{j,z}$ do the same for the outputs. Assume restriction followed by
$\epsilon_j$ realizes the source projection $p_j$ and, on a determining
set $K$, the target projection $q_j$. Suppose that on some open
neighborhood for each $j,x$, for every $k\in K$,
$$
T_z(A(z)x)(i(k))=\int_U F_z(x)(i(u)i(k))\,du,\qquad
t_{j,z}(B_j(z)p_j x)(k)=\int_U f_{j,z}(p_j x)(uk)\,du.
$$
These are smooth weak integrals, including scalar integrability and
the existence of the displayed representing vectors. No separate
normalizing factor is applied to either integral.

Then $q_j A(z)x=B_j(z)p_j x$ on an open neighborhood. Under the weak
meromorphy, source surjectivity and finite target resolution hypotheses
of `RankOneOrdersStatement`, all order bounds at zero descend and ascend.
In particular the ambient family has a pole exactly when a constituent
does. The statement takes the convergence regions and meromorphic
continuations as inputs.
