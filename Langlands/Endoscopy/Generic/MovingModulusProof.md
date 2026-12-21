# The determinant at minus one and its Haar character

`movingModulus` proves `MovingModulusStatement`. Write $C=1+D$ and $d=\dim_F M$.
Evaluate the monic characteristic polynomial of $D$ at $-1$ in the given
algebraically closed extension $K$. For each root $z$ the
strict inequality on $\|z-1\|$ gives
$\|-1-z\|=\|(z-1)+2\|=\|2\|$ by the ultrametric triangle law. The number
of roots with multiplicity is $d$. Taking the norm of the product
and using the isometric inclusion of the base field gives
$\|\det(1+D)\|=\|2\|^d$, since negating the operator does not affect this
norm. In particular the determinant is nonzero, so the linear map is an
equivalence, continuous in both directions by finite dimensionality.

Let $B$ be the closed unit ball in $M$ and $\mu$ an additive Haar measure.
Write $\Delta$ for the additive Haar character and $|\cdot|_F$ for the
scalar Haar modulus. The comap formula for $C$ and
`Langlands.HarmonicAnalysis.map_linearEquiv_addHaar` applied to $C^{-1}$ give

$$\Delta(C)\mu(B)=\mu(C(B))=((C^{-1})_*\mu)(B)
  =|\det(C^{-1})|_F^{-1}\mu(B)=|\det C|_F\mu(B).$$

The volume of $B$ is positive and finite, so it cancels. Finally the
ratio $\det(1+D)/2^d$ has norm one. It preserves the closed unit ball in
$F$ and thus has scalar modulus one. Multiplicativity gives $\Delta(C)=|2|_F^d$.
