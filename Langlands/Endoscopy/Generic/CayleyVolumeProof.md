# The analytic group law in Cayley coordinates

`cayleyVolume` proves `CayleyVolumeStatement`. Near zero the element
$1-i(y)$ is a unit, so the Cayley equation makes $y\mapsto\rho(e(y))$
analytic by the power series for inversion in a complete normed algebra.
Thus $M(a,b)=\rho(e(a)e(b))$ is analytic at the origin. At the origin
$M+1$ is the image of the unit $2\in F$, so it remains invertible near
the origin. Since $e(0)=1$, continuity of the chart, multiplication and
the inverse chart ensures that $y=e^{-1}(e(a)e(b))$ is defined and
lies in the neighborhood where the Cayley equation holds. Rearranging
that equation and applying the left inverse $p$ gives

$$(M+1)i(y)=M-1,\qquad y=p\big((M+1)^{-1}(M-1)\big).$$

Hence the error $f(a,b)=y-(a+b)$ is analytic and has a strict derivative
at the origin. On each axis it vanishes locally by the group identity
and the chart inverse law. Composing with the two linear inclusions and
using uniqueness of the derivative shows that the strict derivative is
zero on both summands, hence zero. This proves `cayleyAddition` without
assuming continuity of $\rho$ or a norm on $G$.

For a proper ultrametric $V$ and a second countable Hausdorff $G$,
`chartVolume` now gives `LocalHaarChart e`. One can choose additive Haar
measure $\mu$ and left Haar measure $\nu$ so that every compact $K$
in a fixed neighborhood of zero has compact image and
$\nu(e(K))=\mu(K)$.
