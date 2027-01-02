# Mixed correlations at infinity

The complementary tests in the restricted comparisons of Arthur §7.4
and Mok §8.4 involve products away from the specified finite places.
`OutsideCorrelationStatement` is an internal closure result for the joint
infinite part of such tests. It uses the [space of infinite
slices](OutsideInfinity.md) of the ordinary adelic Hecke space.

Let the group be connected reductive, with trivial central subgroup in
the Hecke data and identity twisting. For every Borel left Haar measure
$\nu$ on the infinite adelic group, the correlation

$$
  x \longmapsto \int f(a)\,\overline{g(x^{-1}a)}\,d\nu(a)
$$

of any two joint infinite tests lies in the same space. This orientation
is the mixed convolution of the involution of the first root with the
second root when the two roots are $a\mapsto\overline{f(a^{-1})}$ and
$a\mapsto\overline{g(a^{-1})}$.
