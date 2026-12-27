# A torus with prescribed rational image and connected geometric kernel

This is the split-target construction in Mœglin–Waldspurger, volume I,
III.2.2 (2)–(3), pp. 323–324, before restriction of scalars. Write $K$
for the p-adic field `F` in Lean. It plays the role of the splitting
field $E$ in that construction.

Let $I$ be finite, $N>0$ an integer, and $V\subset (K^\times)^I$ a
subgroup containing all $N$th powers. `NormTorusStatement` asserts the
existence of a torus $G$ over $K$ and a morphism
$$
 \pi:G\longrightarrow \mathbb G_m^I
$$
with the following properties.

* The scheme-theoretic kernel is a torus, and its base change to
  $\overline K$ is connected.
* The image of $G(K)$ is precisely $V$ in Laurent coordinates.
* Over $\overline K$ the map is surjective on points with values in
  every test scheme over that field.

The target is the Laurent group scheme, using `ULift` to put the
coordinate set in the universe of $K$. The rational image formula uses
its standard equivalence with tuples of units. The final pullback along
an embedding of a possibly nonsplit torus over the smaller field is a
separate step.
