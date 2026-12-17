# Comparing the dimensions of orbit closures

For an action of $G$ on $Z$ over $S$ and a family $x:T\to Z$,
`Langlands.Ngo.orbitOver` is the map

$$
G\times_S T\longrightarrow Z\times_S T,\qquad (g,t)\longmapsto(gx(t),t).
$$

Retaining the second coordinate permits a dimension argument over an
extension field, even when the image of its point on $S$ has a different
residue field. This auxiliary argument is used to detect membership in the
section orbit from a specialization.

## The fibre

In the self-fibre product of this map, two pairs have the same parameter
$t$ and $g_2^{-1}g_1$ stabilizes $x(t)$. Conversely $g_2$, $t$ and such a
stabilizer element $h$ recover $g_1=g_2h$. The proof of `ratio_isPullback`
implements these operations on morphisms and proves the universal
property of the pullback of the stabilizer projection. The two pullback
descriptions and invariance of fibre dimension under base change prove
`orbitOver_fiber` at every source point under the local finite type
hypotheses.

## The closure

Now let $T=\operatorname{Spec}K$, with $G$ smooth of relative dimension
$d$ and geometrically irreducible, and $Z$ locally of finite type over
$S$. The change of base of $G$ to $K$ is irreducible. Apply
`pointClosureFiberDimension` to its generic point. The image of this point
is generic in the closure of the orbit, and its lift to the fibre is
generic in that fibre, by specialization. The fibre calculation gives

$$
\dim\overline{G_K x}+\dim G_x=d.
$$

Here the stabilizer dimension is measured at the image point in $Z$.
`orbitOver_closure_eq` considers two such orbits with the same finite
stabilizer dimension whose closures are nested. The closures are
irreducible, and their dimensions equal their heights in the order of
nonempty irreducible closed subsets. These heights are equal and finite
by the formula. Strict inclusion would strictly increase height, proving
equality of the closures.
