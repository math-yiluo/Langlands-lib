# The three stable classes in an ordered ordinary row

`Langlands.Endoscopy.Tempered.OrderedLieClassesStatement` identifies the
classes on which matrix slices can be used in an ordinary endoscopic
comparison. This is an auxiliary result for the regular coefficients in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3, Appendix
D.4, pp. 188–189. It combines the pinned description of an image with
regularity for Lie algebra products.

Let $F$ be a nonarchimedean local field of characteristic zero with
algebraic closure $K$. All four group schemes $G,H,L,R$ are affine and
locally of finite type over $F$. Assume an ordinary context for $G,G,H$
with pinned dual groups and identity twist, and ordinary data $D$
satisfying `OrdinaryGeometry` for this context. Suppose $L,R$ are
connected reductive and that the differentials of morphisms $H\to L$
and $H\to R$ together give a continuous linear equivalence
$e:\mathfrak h(F)\simeq\mathfrak l(F)\times\mathfrak r(F)$.

Fix a `FactorIndex` with endoscopic row $y$ and an ordinary diagram
from $y$ to $x\in\mathfrak g(F)$. Denote the set of rational elements
conjugate to $u$ over $K$ in the indicated group by $C(u)$. Then every
$z\in C(y)$ is a row of $D$ and
$$
 \{u\in\mathfrak g(F)\mid D.\mathrm{image}(z,u)\}=C(x).
$$
The three families recorded in the index, in ambient, left and right
order, meet each rational orbit exactly once in
$C(x)$, $C(e(y)_1)$ and $C(e(y)_2)$ respectively. Every member of each
of these three classes is regular in the sense of `LieKernel.Regular`.
The two projected families already represent the stated classes by
definition of the index. The ambient family originally represents an
image fiber.
