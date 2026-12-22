# The quadratic λ-factor at the real place

Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, p. 59, identifies the constant in (2.5.1) with the central epsilon factor of the quadratic sign. For a real nonsquare $d$ the character `realNormCharacter` has parity one and exponent zero. Its value on any real unit is `normWeight d`, since the norms are precisely the positive units.

For $a\in\mathbb R^\times$ use $\psi_a(x)=\exp(2\pi i ax)$ and $\sqrt{|a|}\,dx$ with $dx$ Lebesgue measure. On Schwartz functions `realFourier` has kernel $\psi_a(xy)$ for this measure. To check self-duality, write this transform as $\sqrt{|a|}$ times the standard inverse Fourier transform evaluated at $ay$. In the second integral, changing variables by $a$ contributes $|a|^{-1}$, cancelling the two scale factors. Standard Fourier inversion gives `realFourier_twice`, reflection in zero.

The constant `realLambda a` is `RealCharacterData.epsilon` for that character, additive parameter and measure at $s=1/2$. The formula `realLambda_zeta` verifies
$$Z(\mathcal F_a f,1,1/2)=\lambda(a) Z(f,1,1/2)$$
for the odd real Tate integral. In the standard functional equation both gamma factors become $\Gamma_{\mathbb R}(3/2)$ and cancel. Dilation gives the formula for arbitrary $a$.

In the explicit epsilon expression, $|a|^{-1/2}$ cancels the measure scale. Thus $\lambda(a)=i\operatorname{sgn}(a)$, $\lambda(1)=i$, $\lambda(a)^2=-1$ and $\lambda(ca)=\kappa(c)\lambda(a)$.
