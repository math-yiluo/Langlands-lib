# Independence of compatible measures from the geometric pointing

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §1.4.4 and (1.4.5), pp. 13–14, describes the centralizer torus using a choice of lift. The paragraph preceding Theorem 1.12.7, p. 25, uses the comparison of two such tori to match Haar measures. The following criterion explains why changing the lift and frame together on both sides preserves that comparison. See also Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173.

## Transport of pointings

Write $M,N$ for two Cartan twists with a common outer torsor. On a [pointing](../PointedTranslation.md) consisting of a frame $s$ and a lift $x$, `mapPointing M N g` keeps $s$ and replaces $x$ by $g(x)$. The lemma `mapPointing_cover` applies the commutative square of quotient maps to $x$. Given a Weyl scheme isomorphism inducing $e$ on constant labels and equivariance on the test scheme, `mapPointing_translate` proves
$$
 g_*(t\cdot(w,d))=g_*(t)\cdot(e(w),d).
$$
The frame components agree by construction. The lift calculation uses equivariance at the label $w^{-1}$ and $e(w^{-1})=e(w)^{-1}$.

## Coordinate criterion

`HaarPointingStatement` assumes a [paired comparison](ToralDescent.md), compatible outer actions, invertibility of the second lattice index and good characteristic for the first datum. Take a regular quotient point over a nonarchimedean local field $F$ and two pointings $t,t'$ above it over a separable closure. On each side take integral identifications of the split character lattice with the geometric characters of an affine commutative group scheme over $F$. Write $l,l'$ for the two identifications on the first side and $m,m'$ for those on the second.

Assume covariance of these coordinates. Whenever $t'=t\cdot q$, the new $l'$ is $l$ precomposed with the action of `weylLift a q` on characters. The second hypothesis uses the analogous rule for any label relating $g_*(t)$ to $g_*(t')$. The statement asserts compatibility of the resulting two changes of basis with rational character pullback and the equivalence
$$
 \operatorname{PairedHaar}(\psi,l,m,\mu,\nu)
 \quad\Longleftrightarrow\quad
 \operatorname{PairedHaar}(\psi,l',m',\mu,\nu).
$$

Indeed, [simple transitivity over geometric regular points](../PointedMonodromy.md) and the frame action supply $q$. Use the [paired Weyl action](PairedWeylTwist.md) to transport the change to the other side. The maps $l'^{-1}l$ and $m'^{-1}m$ are the actions of the inverse labels, so the [semidirect product comparison](WeylMonodromy.md) at $q^{-1}$ gives the rational square. This is the hypothesis for the [change of coordinates in Haar transport](TorusHaar.md). Constructing the identifications for the actual regular centralizers and proving their covariance are separate geometric ingredients. Existence of matching measures is also separate from this invariance criterion.
