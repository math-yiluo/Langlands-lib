# Radial integration of a derivative on the two sheets

Inverting the orbital difference in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1), leads to the following elementary identity. Given $b\ne 0$ and $H\in C_c^\infty(\mathbb R,\mathbb C)$, put $w(r)=\sqrt{r^2+b^2}$. The function `radial H b` is
$$R(r)=\frac{H'(w(r))-H'(-w(r))}{w(r)}.$$
The denominator is the sheet weight from the real Jacobian calculation. Here $b$ denotes the signed height at radius zero. In torus coordinates $r_0+s\eta$ it can be taken to be $\sqrt{-d}\,s$.

The identity `radial_integral` is
$$\int_{\mathbb R^2} R(\sqrt{x^2+v^2})\,dx\,dv=-2\pi\bigl(H(b)+H(-b)\bigr).$$
Indeed, differentiating $H(w(r))+H(-w(r))$ gives $rR(r)$, and the sum has compact support since $w(r)\ge |r|$. Integrating this derivative on the positive half-line gives the negative of the sum at zero. Identifying the plane with $\mathbb C$ by the volume preserving real and imaginary coordinate map, radial integration gives the factor twice the area of the unit disk.
