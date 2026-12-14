# Frequency and position marginals

With the uncentered Wigner transform of `PhaseWigner` and the positive
Fourier transform $F$, `integral_phaseWigner_mul_pairing` proves

$$\int W_f(z,-(u+v)) b(z,v)\,d\mu(z)=\overline{Ff(u)}Ff(v).$$

Here the pairing is biadditive with measurable sections in its first
argument. The measure is s-finite and right translation invariant on the
measurable additive group, and $f$ is measurable and integrable.
The formula comes from multiplying the two Fourier integrals. Put
$g_y(x)=f(x)b(x,y)$. The product $\overline{g_u(x)}g_v(z-x)$ is integrable
on the product space by `measurePreserving_prod_sub_swap`. Integration in
$x$ first produces the displayed Wigner integral by biadditivity. Reversing
the order and translating $z$ gives the right hand side.

`HasSquareIntegralBound` combines integrability of the magnitude of a slice
with a bound on a squared modulus by its integral.

The diagonal case $u=v=y$ bounds $|Ff(y)|^2$ by the integral of the
Wigner magnitude in position at frequency $-2y$. This bound can therefore
be used to establish decay of $Ff$ before proving it integrable.

When the pairing is symmetric and jointly measurable, the measure is also
invariant under left translation and negation, and $Ff$ is measurable and
integrable with Fourier inversion holding for $f$, the same argument applies
to $Ff$ at $-x$. `phaseWigner_fourier` and invariance under negation then
bound $|f(x)|^2$ by the integral of the Wigner magnitude in frequency at
position $2x$. Both estimates include integrability of the respective slice.
