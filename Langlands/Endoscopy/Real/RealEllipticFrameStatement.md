# Real signed frames and the zero frequency

[Kaletha–Mezo, §6.9 following (6.9.3)](https://arxiv.org/abs/2605.06922v1) use the chamber of a generic real embedding. Here the even orthogonal vector representation has $m$ ordinary planes and a final plane of frequency zero. We relate the signed coordinates in `EllipticPlanes.ComplexChart` to the split coordinates used for the coadjoint limit in `EllipticCorner.of_cone`.

## Orientation

Let $e$ be a real isometric chart of signs $s$ on $H^m\perp\langle 2,-2d\rangle$, and $E$ its complex chart in isotropic pairs. For $r^2=d$, write $C_r$ for the change of basis that sends the final binary coordinates $(x,y)$ to $(x+ry,x-ry)$. The frame $Q=C_r E^{-1}$ takes paired axes to split vector coordinates. `isometry` proves that $Q$ preserves the pairing by computing the contribution of the last two coordinates. `rotation` intertwines diagonal torus action with the rotations defined by $E$, transported by $C_r$.

`RealEllipticFrameStatement` is a derived assertion. It asks for charts $f,F$ with the same signs, identical complex coordinates on every ordinary plane and $\det(C_r F^{-1})=1$. Its motivation is that the determinant of a paired isometry is $\pm1$. When the determinant is negative one can interchange the final isotropic coordinates. This corresponds on the last real plane to complex conjugation times its sign. The assertion includes $m=0$.

## The conjugate columns

Given the real signature test, `squareRoot` chooses $r$ real for odd $m$ and purely imaginary for even $m$. In the latter case conjugation exchanges the last two output axes. In either case `inverse_pair` uses the descent rule of $E$ to express the right input column as the conjugate of the left times the plane sign before applying $C_r$. Thus `columns` gives exactly `EllipticCorner.Columns`, including the output permutation.

## The functional and the signs

For real weights $w_i$ on the ordinary planes, `differential` uses the linear functional

$$T\longmapsto\sum_{i\in\mathrm{Fin}(m)} w_i \sum_j Q_{j,i^-}(TQ)_{j^*,i^+},$$

where $j^*$ is the opposite axis and $i^+,i^-$ are the left and right axes of plane $i$. Pairing with arbitrary vectors detects each coordinate. Consequently equal ordinary coordinates give equal ordinary columns of the inverse charts and `differential_same` proves independence of the orientation change. For a lift of the oriented frame the inner sum on a conjugated matrix extracts its original left diagonal entry. For $m>0$, the Killing form formula and skew symmetry then identify the representing element as the diagonal Cartan element with entries $\pm w_i/(4m)$ and two final zeros.

`alternating_of_cone` assumes a complex covering in the vector representation, a compatible Lie realization, torus and actions, and the orientation, corner, Killing, triple, cone and exponential assertions. For strictly decreasing positive ordinary weights and a square root with the specified conjugation law, it lifts the oriented frame and applies `EllipticCorner.of_cone` to the unchanged functional. If the coadjoint limit `InCone` holds, the signs alternate starting with $+1$ and ending with $(-1)^m$. The limit itself and the representation-theoretic link to genericity remain hypotheses or separate issues.
