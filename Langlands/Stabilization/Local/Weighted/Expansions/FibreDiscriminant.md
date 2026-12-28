# Discriminant normalization on a twisting fibre

`FibreDiscriminantStatement` supplies the differential comparison used
in the orbital integral restriction of Mœglin–Waldspurger, volume I,
III.2.4, pp. 326–327, in the chart of III.2.3. This is a derived
normalization lemma. It only needs the two-sided action identity for
the chart, a closed inclusion $i:G\to H$ identifying $G$ with the
kernel of the fppf quotient $q:H\to D$, a connected reductive $H$,
and a torus $D$. The ground field has characteristic zero. The
affineness and local finite type assumptions give the Lie algebra and
finite-dimensional determinant constructions.

For $x\in G(k)$ let $a$ be the differential of
$g\mapsto x\theta(g)x^{-1}$ and $b$ that of conjugation by $j(x)$.
The map $\ell=di$ is injective and $b\ell=\ell a$. Each class modulo
the image of $\ell$ has a representative fixed by $b$. These are the
properties in `FixedExtension` used in `RestrictionChart`, with the
linear map specified here.

The determinant of $1-a$ on the quotient by its kernel equals the
corresponding determinant for $1-b$. Over a non-archimedean local
field this gives the equality of `sqrtDiscriminant` factors, using the
square root of the residue-normalized absolute value. This comparison
holds for every chart point, independently of regularity and of the
choice of orbital measures.
