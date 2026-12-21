# Smooth division of Cartan distance

This calculation derives a rescaling factor for the radial change of variables in `KPArchRadialTransfer` from the hyperbolic Jacobian `powerJac` of `KPArchPowerDensity`. Write $r=2(\cosh t-1)$ with $t=\mathrm{gapInv}(r)$, for $r\ge 0$. For a positive integer $n$, `rootGapFactor` is

$$ b_n(r)=\frac{n}{\mathrm{powerJac}(n,t/(2n))}. $$

It is smooth on the closed half-line, strictly positive and has value $1/n$ at zero. `rootGapFactor_sq` proves that $b_n(r)^2r=2(\cosh(t/n)-1)$. This gives the multiplier on square roots of excess without dividing by a vanishing quantity at the compact orbit.

The proof first identifies the Jacobian at $u$ with $n U_{n-1}(\cosh u)$, using `powerJac_mul` and the Chebyshev identity for $U$ away from zero and evaluating directly at zero. The function `rootCosh` gives $\cosh(t/n)$, where the Chebyshev polynomial $T_n$ has derivative $\mathrm{powerJac}(n,t/n)>0$ and value $1+r/2$. At each point, the inverse function theorem yields a smooth local inverse. Continuity of `rootCosh` on the half-line identifies it locally with that inverse applied to $1+r/2$, including at $r=0$. Polynomial composition now gives `contDiffOn_powerJac_root` for every positive divisor of the distance, and smooth division gives the claimed regularity of $b_n$. Finally, the double angle formula $\mathrm{gap}(2u)=(2\sinh u)^2$ and `powerJac_mul` prove the squared identity.
