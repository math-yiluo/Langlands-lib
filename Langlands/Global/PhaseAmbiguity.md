# Autocorrelation of a quadratic phase integral

For an additive group with measure $μ$, a circle-valued pairing $b$, and a complex test $f$, `phaseAmbiguity` is

$$ A_f(z,w)=\int \overline{f(x)} f(x+z) \overline{b(x,w)}\,dμ(x). $$

The displacement envelope `phaseOverlap` is $H_f(z)=\int |f(x)| |f(x+z)|\,dμ(x)$. The triangle inequality gives $|A_f(z,w)|≤H_f(z)$. Assume that $b$ is biadditive, $f$ and its positive Fourier transform $F$ are measurable and integrable, the pairing is jointly measurable, and Fourier inversion holds for $f$. In `norm_phaseAmbiguity_le_fourier` we insert the inverse Fourier integral for $f(x+z)$. The product of the two integrable absolute values justifies Fubini, and the inner integral gives $\overline{F(y+w)}$. Taking absolute values yields $|A_f(z,w)|≤ H_F(w)$.

For an inverse quadratic phase, `norm_quadratic_integral_sq_le` gives

$$ \left|\int f(x)q(x)^{-1}\,dμ(x)\right|^2 ≤ \int |A_f(z,Tz)|\,dμ(z) $$

under the polarization law $q(x+z)=q(x)q(z)b(x,Tz)$ and the stated measurability and integrability hypotheses. With $g=f/q$, the shear $(z,x)↦(x,x+z)$ preserves product measure by translation invariance. Thus $\overline{g(x)}g(x+z)$ is integrable. Integrating first in $x$ gives $A_f(z,Tz)\overline{q(z)}$. The other order gives the squared norm on the left. The estimate follows by the triangle inequality. These identities are derived to control phase integrals by the two displacements along a graph.
