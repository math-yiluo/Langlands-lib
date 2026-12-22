# Real transfer through the singular elements

This is a direct real calculation for the elliptic transfer formula of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1) and Example 3.37. Use $d<0$, $z=a+b\eta$ on the norm-one ellipse, and a compactly supported smooth complex function $f$ in the four real coordinates of `RealSheets.matrixCoords`. The group test is `restrict f`. Write $\mu$ for group Haar measure, $dt$ for torus measure, $t\in\mathbb R^\times$ for the pinning scale, $L$ for the complex normalization parameter and $C_\mu(d)$ for `RealPlane.scale`.

The function `transferPlane` on $\mathbb R^2$ is
$$\operatorname{sgn}(t)\,L\,2\sqrt{-d}\,\frac{C_\mu(d)}{dt(T)}
       \,\mathrm{integral}(d,f,(a,b)).$$
Its restriction `transfer` to the ellipse is continuous, invariant under inversion and agrees on $b\ne 0$ with `regularTransfer` for the representatives $M_d(z)$ and $M_d(z^{-1})$. As in the group integral formula, division uses Lean's total operations. The quotient comparison assumes compatible measures. The formula on the whole plane is smooth, including at $(\pm1,0)$, by the smoothness of the symmetric slope integral.

Indeed, the real norm group consists of the positive reals. In particular $-1$ represents the second class. Factoring the absolute discriminant shows that
$$\kappa(b)\sqrt{|4db^2|}=2\sqrt{-d}\,b.$$
The factor $b$ combines with the group orbital difference by `groupOrbit_difference`. This proves agreement on the regular set. Cayley density and continuity then give inversion invariance and uniqueness. For any choice of nonnorm representative and compatible quotient measures, `transfers_iff` characterizes ordinary transfer among continuous functions by equality with this formula. The two corresponding equivalences apply to the associated genuine and auxiliary functions when $L^2=-1$, with the indicated character and parameter identities for the auxiliary comparison. No choice of real additive character is required for these parameterized formulas.
