# A common exceptional set for spherical action

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
uses a product test with the spherical unit away from a finite set $S$
in the argument for (3.5.9). `HeckeUniformSphericalStatement` is a derived
criterion for applying this construction simultaneously to a family of
representations. In particular, the representations may come from an
auxiliary expansion with no given embedding in the discrete spectrum.

Assume `HeckeOutsideHaarStatement`. Fix a Hecke stage for a connected
reductive group locally of finite type over a number field, with trivial
central subgroup in the test data. There exists a finite set $V$ of finite
places containing the stage's exceptional set with the following property.
Take any product presentation at a finite set $S$ containing infinity and
$V$, with the prescribed spectral levels away from $S$. For every
inner-product-preserving, topologically irreducible test action on the
adelic group, there is a function $c$ on the group such that

$$
\sum_{x\in KgK/K} \pi(x)v=c(g)v
$$

for every $g$ trivial at $S$, every choice of a finite transversal and
every vector $v$ fixed by the outside unit subgroup $K$. Here the sum
uses one representative per coset. The function may depend on the action
and the presentation. If the fixed space is zero the condition is vacuous.

The uniformity comes from commutativity of the outside Hecke algebra
beyond a bound depending on the group and levels. A single product
presentation with matching levels supplies compact open outside level data
via the outside unit calculation. The scalar action then follows from the
unitary spherical character theorem for the commutative algebra.
