# Coset formula for a positive-normalized ordinary row

Let $U$ be a local Lie family at a regular parameter $b$. Suppose each
rational orbit in the ambient Lie algebra is closed, and the stabilizer
measures are transported from one measure on a torus $T$ by topological
group isomorphisms. Write $T^0$ for the maximal compact subgroup of
$T(F)$ and $T^+$ for its topologically unipotent subgroup. For each
rational class $c$, `LocalLieFamily.torusCosets` uses the given integral
subgroup and the image of $T^0$ in the stabilizer. The image is compact
by the homeomorphism and contains every compact subgroup by the norm
kernel characterization of $T^0$. Closedness gives the compact support
bound through `LocalLieFamily.unitCosets`.

`LocalLieFamily.positiveValue_eq_count` identifies the value with positive
subgroups of mass one as

$$
 [T^0:T^+]^{-1}\sum_c |D(X_c)|_F^{1/2} N_c,
$$

where $N_c$ is the weighted count in `LieSumData.UnitCosets.count`.
This derives the formula from `TorusClassCount` and `PairedLocalMass`.
If a rational class exists, `InducedByTorus.exists_positive_mass` pulls
back the compact open subgroup $T^+$ to that stabilizer. Its Haar measure
is finite and positive. Transport gives the same mass in every class,
so the common factor from `positiveValue_eq` agrees with the factor in
`torusClassCount_local`. If there are no rational classes, both sums
vanish and the proof requires no hypothesis on the mass.
