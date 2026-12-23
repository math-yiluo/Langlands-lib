# Compact transverse derivatives

To study the image of the real elliptic orbital difference in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1), start with any smooth compactly supported function $H(a,w)$ on the plane. The relation `Transverse H f` prescribes
$$f((a,w),y)=\frac{\partial H}{\partial w}(a,w)\qquad\text{for }\|y\|_\infty\le |w|.$$
The theorem `exists_transverse` gives such a smooth compactly supported function of all four variables. The derivative has compact support. Choose a smooth cutoff in $y$ equal to one on a ball whose radius exceeds the bound for $|w|$ on that support. Multiplying by this cutoff preserves the prescribed values.

At $d<0$ and $b\ne0$, both sheet heights $\pm w$ for $w=\sqrt{x^2+v^2-db^2}$ satisfy $\|(x,v)\|_\infty\le w$. Thus the density in the plane formula is exactly `radial` for the slice $u\mapsto H(a,u)$ with signed parameter $s=\sqrt{-d}\,b$. The slice is compactly supported by projection. Applying the [radial integral](RealRadial.md) gives `Transverse.integral_eq`,
$$\mathrm{integral}(d,f,(a,b))=-2\pi\bigl(H(a,s)+H(a,-s)\bigr).$$
