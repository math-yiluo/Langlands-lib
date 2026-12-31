# A fixed Weyl scalar for the insertion

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.2, p. 1148, use the rational normalizer of the **twisted** Levi space
modulo the ordinary Levi. X.7.2, p. 1228, requires a nonzero scalar
independent of the test. `InsertionScalar.Statement` addresses independence
from the presentation of the selected Levi in this computation.

For an adelic proper Levi map $R$ from the selected Levi $M$ into $G$,
`pair R` retains the underlying rational parabolic and Levi maps. Its
simultaneous twisted normalizer is the functor of points of the selected
space. The first assertion places the origin of $R$ in that space.
`weyl R` consists of the cosets $gM(F)$ for $g\in G(F)$ whose twisted
conjugation carries this functor onto itself, tested on every scheme over
$F$. The set is finite and nonempty. Consequently
$$
  \operatorname{scalar}(R)=-|W(\tilde M)|^{-1}\ne 0.
$$
The minus sign corresponds to the ordinary minus endoscopic difference
with the reversed local difference in epsilon. The assertion here concerns the normalization and
its invariance, independently of the geometric identity.

Suppose a chart $A$ has the same embedded Levi via an isomorphism of its
underlying group with $M$, and its twisted space contains the origin of
$R$. Then the two simultaneous normalizers agree on all test schemes.
Thus `A.weyl A` and `weyl R` agree as sets of rational cosets and give the
same negative reciprocal. This allows different parabolic presentations
and chart origins for different tests or levels.
