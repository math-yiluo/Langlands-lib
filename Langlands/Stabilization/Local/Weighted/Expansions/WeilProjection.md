# Restriction of a geometrically split projection

Mœglin–Waldspurger, volume I, III.2.2 (2)–(3), pp. 323–324, use the
induced torus associated with a finite splitting field and construct
a map onto it with connected kernel and a prescribed image on rational
points. `WeilProjectionStatement` isolates the passage from a construction
over the splitting field to that induced torus. This is a general lemma
for a finite separable extension $K/k$.

Suppose $q:G\to H$ is a homomorphism of affine tori of locally finite
type over $K$, with torus kernel. Require that after extending to an
algebraic closure of $K$ the map be surjective on points of **every**
test scheme. The projection obtained from the split chart of the norm
equations has this property.

The two Weil restrictions and the scheme-theoretic kernel of the
restricted map are tori. After base change to an algebraic closure of
$k$, the restricted map admits a section as a group homomorphism. The
rational comparison is fixed by `AffineWeil.basePointsEquiv`, which
uses $K\otimes_k k\to K$, $a\otimes b\mapsto ab$. Under this comparison
the restricted map on $k$-points is exactly $q$ on $K$-points. In
particular geometric splitting makes no assertion of rational
surjectivity.
