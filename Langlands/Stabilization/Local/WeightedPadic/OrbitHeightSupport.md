# Valuation support on one ordinary orbit

Let $X$ be a source space over a nonarchimedean local field and let $G$
be its group of rational points. Write $p$ for
`Plancherel.rationalValuationImageProjection X.G`, the map to the discrete
image of the valuations of all rational characters. The image group uses
multiplicative notation. Take compact locally constant tests $h,f$ on $G$.

`OrbitHeightSupport` asks that for each ordinary Fourier datum and orbit,
the associated normalized character integral $C_h$ satisfy

$$p(\operatorname{supp}C_h)\subset p(\operatorname{supp}h).$$

Here support means the set of nonzero values. The second conclusion
asks for a finite set $E$ depending only on the tests such that

$$
 \int_G \overline{f(y)}\,\omega(g)\,C_h(g^{-1}y\alpha(g))\,dy=0
 \qquad\text{if } p(g^{-1}\alpha(g))\notin E
$$

simultaneously for all the data and orbits. Indeed one expects to take
$E=p(\operatorname{supp}h)\,p(\operatorname{supp}f)^{-1}$.
The statement allows arbitrary characteristic and imposes no additional
condition on the character of the source.

This is an internal support refinement for the moving central directions
in J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2
(`waldspurger-2012-formule-traces-locale-tordue`), §§3.1–3.2, pp. 48–49.
The source uses Schwartz decay of the packet along the center. The support
assertion for a compact test is motivated by the invariance of the orbit
measure and density under unitary unramified twists together with
`semistandardInducedCharacterTwist`. Such characters separate the discrete
valuation image by `torusCharacter_injective`. The second conclusion
then follows from the group homomorphism property and compactness of the
test supports. The assertion puts no bound on the remaining Cartan
directions.
