# Product volume in Heisenberg coordinates

This internal change of variables addresses the measure in the unnormalized smooth integral motivated by AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. `AngleChart` uses the measure `angleMeasure` on the plane and an angle in $(0,\pi)$. Its density against planar volume and restricted Lebesgue measure is $4(1+|z|^2)/\sin^2\theta$.

Let $T_\theta$ be a real linear isometry of the complex plane onto itself such that $(z,\theta)\mapsto T_\theta z$ is measurable. `coordinates_volume` proves that the map

$$
 (z,\theta)\longmapsto (2 T_\theta z, (1+|z|^2)\cot\theta)
$$

pushes `angleMeasure` to the product of ordinary planar and real Lebesgue volumes. In `reflection_volume`, $T_\theta z=e^{-2i(\theta-\pi/2)}\bar z$. This is the reflection with the phase of $(1+i\cot\theta)/(1-i\cot\theta)$ on the open angle interval. The conclusion is a measure identity on the coordinate spaces. It does not identify a particular group quotient with those spaces.

Tonelli's theorem first allows the isometry to act at fixed angle. It preserves both planar volume and the radial density. With $z$ fixed, the cotangent substitution scaled by $r=1+|z|^2>0$ maps the angle interval injectively onto the line. The absolute derivative is $r/\sin^2\theta$. The one-dimensional change of variables for nonnegative integrands therefore leaves four times product volume. Finally real scalar multiplication by two on the complex plane pushes planar volume to one quarter of itself by its real dimension two. Composition gives the asserted measure identity, with all three maps measurable.
