# Strict decay inequalities from matched height profiles

Let $x$ be a decreasing real profile. Require $x_i-x_j\ge 1$ whenever
$i<j$ have equal source labels and $s_i-s_j=1$. For any real vector $y$
with sum zero, suppose $x\cdot y>0$ and
$(x\circ\tau)\cdot y\le x\cdot y$ for every permutation $\tau$.
`HasDatumPacketEvaluation.matched_positive` gives the strict inequality
$\operatorname{Re}(s)\cdot y>0$ for every packet evaluation at $s$.
The ordering condition on $x$ permits ties.

`gramRayDecay y A` consists of kernels $G$ such that for each fixed $z$
there is a real $M$ with

$$|G(ty,z+ry)|\le M \exp(-tA)\exp(rA)$$

for all real $t$ and all $r\ge 0$. This is a complex submodule stable under
translation in the second argument. The definition combines two estimates
needed by `HasDecayingGramRay.of_bound`. On the diagonal the exponential
factors cancel. With second argument fixed, the first factor forces decay
when $A>0$. For a Gram kernel in a complete complex inner product space,
`positive_of_gramRayDecay` then follows by weak convergence tested against
the vector realizing the exponential.

`HeightIntervalChart.planeEntry_decay` estimates a single Weyl integral by
taking absolute values. Its rate $A$ is the dot product of the real slots
with $y$, provided the permuted slots give a rate at most $A$. The
remaining height factor from the fixed translation has constant modulus on
the plane. Integrability of the weighted kernels permits the same estimate
on their sum in `DatumGramContour.groupedEntry_decay`.

The packet argument takes the singleton plane obtained by projecting $2x$
to the weighted centre space. The projection subtracts a constant, which
preserves all real differences and all pairings with $y$ or its
permutations. The matching unit walls have gaps at least two, so
`HasDominantBounds.exists_gram_of_segment` removes the other potential
poles by finite differences and transfers the estimate from this plane to
a Gram kernel retaining the exponential evaluation. Its rate is
$2x\cdot y>0$. This gives the asserted strict inequality.
