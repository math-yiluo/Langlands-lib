# Vanishing of an orbital integral in parabolic coordinates

`ParabolicOrbitalVanishingStatement` is an internal reduction for the Selberg
principle in Harish-Chandra, *Discrete series for semisimple Lie groups II*,
Acta Math. 116 (1966), §33, Theorem 11, printed p. 78. It takes the spherical
estimate `ConstantTermXiEstimateStatement` as a hypothesis. Let $G$ have inner
type and let $f$ be smooth and center-finite with `RapidXiDecay` on ${}^0G$.
Let $P$ have a nontrivial split zero part and write $\gamma=t\exp Y$, with
$t\in{}^0L$ and $Y$ in that split zero part.

For $l\in{}^0L$ put $z_l=l^{-1}tl\exp Y$. Assume $\operatorname{Ad}(z_l)-1$
is injective on the nilradical for every $l$. Suppose the supplied centralizer
quotient measure is a scalar multiple of the image of product Haar measure on
${}^0L\times N\times K$ under $(l,n,k)\mapsto [lnk]$. Then the orbital
integral of the restriction of $f$ at $\gamma$ is zero.

The hypotheses separate the measure comparison and the fixed-vector condition
from the nilradical constant-term argument. The full zero group of the Levi
is integrated here. The conclusion concerns the Library's Bochner integral,
which is defined to be zero in the nonintegrable case. It does not assert
absolute convergence of the orbital integral.
