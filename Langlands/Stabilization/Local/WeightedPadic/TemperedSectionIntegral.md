# Comparing the two integrals of section pairings

`TemperedInduction.compare_integrals` is a change of variables for the two
covariance laws of a pair of sections at an imaginary parameter. Write $i$ for the ordinary Levi map,
$j(m)=i(m)z$ for the twisted map, $r$ for the chart root and $\alpha$ for
the ambient automorphism. Given a continuous right $K$-invariant cutoff
$C$, consider

$$D(x)=\int_M\int_U C(u i(m)x)\,du\,dm.$$

`decompose` obtains $G=i(M)UK$ from the closedness of the parabolic image,
compactness of $K$, and full measure of the product by the ordinary chart
formula. `mass_eq` uses this decomposition. The compact factor drops out by
right invariance of $C$. Right translations of $m$ and $u$ remove the other
two factors after conjugating the radical element by the Levi element.
Right invariance of Haar measure on the radical follows from its cover by
compact open subgroups. Hence $D(x)=D(1)$.

For an integrable product $C\varphi$, use the ordinary Iwasawa formula and
integrate first in $u$, then $m$, then $k$. The assumed covariance of
$\varphi$ contributes $(r(m)/r(1))^2$, the Haar character of ordinary
conjugation on $U$. Changing the radical variable absorbs that character,
leaving the integral of $D(k)\varphi(k)$ over $K$.

For $C\chi$ use `TwistedIwasawa.twistedIwasawa` followed by right translation
by $d^{-1}$. The point $j(m)\alpha(uk)d^{-1}$ equals
$\operatorname{ad}_U(m)(u)i(m)z\alpha(k)d^{-1}$. Now the assumed factor
$r(m)^2$ is the Haar character of $\operatorname{ad}_U(m)$, and the same
calculation leaves $D(z\alpha(k)d^{-1})\varphi(k)$. The two integrals
therefore agree. This argument does not divide by the common mass.
