# Detecting compactly supported coefficients with characters

`CharacterFibreDetectionStatement` is a derived lemma for the last step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.2.1, proof of (6), printed p. 497. There the authors use II.1.10 (5),
printed p. 215, after combining components in the same central orbit of
derived cosets and averaging over the finite intersection of the auxiliary
centre with the derived group.

Let $G$ be connected reductive over $\mathbb R$, let $N$ be the image of the
real points of the derived subgroup, and fix a geometrically inner twist
and its group chart. Take a finite family of continuous maps
$a_i:Y\to G(\mathbb R)$ on a locally compact Hausdorff space with a Borel
measure positive on open nonempty sets. Give each map a continuous,
compactly supported, integrable complex coefficient $F_i$. If $Na_i(y)=Na_j(z)$,
require $i=j$ and $F_i(y)=F_j(z)$. In the application $a_i(c)=c x_i$,
so the first requirement separates the central orbits and the second is
constancy on the fibres within each orbit.

Suppose that for every smooth complex multiplicative character $\mu$ invariant
under the twisted conjugation action and constant on the left $N$-cosets,
$$
  \sum_i \int_Y \mu(a_i(y)) F_i(y)\,d\nu(y)=0.
$$
Then every $F_i$ vanishes everywhere. The characters are the normalized
multipliers in the chart. Unitarity is unnecessary since the coefficients
have compact support.

This follows from `DerivedCharactersStatement` and `FibreDetectionStatement`.
On the union of the compact support images, pass to the compact image of the
family of separating characters. Continuous functions constant on the
cosets descend to this image. Products and complex conjugates preserve the
allowed characters, so Stone–Weierstrass gives uniform approximation there
by their linear combinations. The integral identities therefore extend to
the smooth fibre weights used in `FibreDetectionStatement`. This is a
coefficient lemma. It does not assume that every geometric distribution
supported on a derived coset is an eigenvector for the multipliers.
