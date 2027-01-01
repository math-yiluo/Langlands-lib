# Weyl quotient comparison inside a product Levi

`ArthurLeviOrbitStatement` treats a moving factor of a Levi product in the
regular comparison for AGIKMS §6.2. It applies with the merged general linear
group in the moving position, or with the smaller classical group in that
position for an inner reflection.

`LeviInsertion` consists of a semidirect decomposition of an outer subgroup
$Q$ with Levi $L$ and a topological group isomorphism $L\simeq W\times H$.
Write $j$ for the inclusion of the second factor and $P$ for projection of
$Q$ to the product. Let $N'$ be the ambient radical and $N$ the radical in
$H$. The radical conditions are $N'\subset Q$ and
$$
  x\in N'\quad\Longleftrightarrow\quad P(x)\in\{1\}\times N
  \qquad(x\in Q).
$$
Assume the inverse Weyl representatives differ after inclusion by a left
factor in the ambient parabolic. The two groups are locally compact,
Hausdorff and nonarchimedean, and $H$ is second countable.

The remaining `Tests` require that every compact subset of $N$ lie in a
compact subgroup and that there be compact open subgroups of the two
radicals compatible with inclusion and second projection. In Weyl
coordinates the measures must be right invariant with the same finite
positive mass on the two compact orbits, as in `Calibrated`.

The conclusion gives continuity and radical inclusion for $j$, the
intersection and covering conditions of `OrbitData`, common measured
coordinates, and a homeomorphism $[n]\mapsto[j(n)]$ preserving measure
after both transports to the pullback quotients. Comparison of the
normalizing factors is independent of these hypotheses.
