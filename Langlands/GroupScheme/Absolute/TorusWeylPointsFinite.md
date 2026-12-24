# The finite Weyl quotient on rational points

`Langlands.GroupScheme.torusWeylPointsFinite` proves
`TorusWeylPointsFiniteStatement` by the action on the character lattice.
Let $j:S\to G$ be a maximal torus over an algebraically closed field $k$,
and write $T$ for its image on rational points.

Suppose $g\in G(k)$ normalizes $T$. The range of
$\operatorname{Int}(g)\circ j$ on rational points lies in $T$.
The source is smooth, hence reduced and locally of finite type, and $j$
is a closed immersion. By `SubgroupFunctor.range_le_of_algClosed_points`,
this containment holds on every test scheme. Applying the same argument to
$g^{-1}$ shows that $g$ belongs to the normalizer functor evaluated at
$k$. Thus $N_{G(k)}(T)$ is contained in `normalizerPoints j`, the group of
points inducing scheme automorphisms of $S$ by conjugation.

Over $k$ the torus splits. `splitTorusWeylImageFinite` gives finite image
for the action of `normalizerPoints j` on the character lattice.
`IsSplitTorus.weylAction_ker` identifies its kernel with the subgroup
of `centralizerPoints j`. The first isomorphism theorem gives this
subgroup finite index. Restricting the action to $N_{G(k)}(T)$ preserves
finiteness of the index of the kernel. Every point in this kernel commutes
with $T$ by evaluation on the base test. Enlarging the kernel to
$C_{G(k)}(T)$ therefore still gives finite index, as required.
