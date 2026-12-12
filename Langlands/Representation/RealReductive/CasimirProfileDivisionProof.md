# Proof of division of a Casimir multiplier at a transform zero

Write \(L_f(c)=\int_{\mathbb R} e^{cx}f(x)\,dx\) and take \(\lambda=\sqrt w\) with the same convention as `CasimirMultiplier.transform`. For a profile \(f\) supported in \([-r,r]\), integration by parts gives \(L_{f'-cf}(z)=-(z+c)L_f(z)\). If \(L_g(-c)=0\), the function
\[
 x\longmapsto e^{cx}\int_{-r}^x e^{-ct}g(t)\,dt
\]
is supported in the same interval and solves \(f'-cf=g\).

Evenness of \(\alpha\) gives \(L_\alpha(-\lambda)=L_\alpha(\lambda)=0\). Solve \(v'-\lambda v=\alpha\) by the displayed primitive. If \(\lambda\ne 0\), the integration by parts identity at \(z=\lambda\) gives \(L_v(\lambda)=0\). If \(\lambda=0\), then \(v'=\alpha\) and the integral of \(x\alpha(x)\) is zero by oddness. Integration by parts with weight \(x\) gives \(\int v=0\).

The same primitive now solves \(u'+\lambda u=v\). The two derivative identities give \(L_\alpha(z)=(z^2-w)L_u(z)\). Averaging \(u(x)\) and \(u(-x)\) gives an even smooth profile \(\beta\) of the same radius. Applying the transform identity at both signs of the square root gives \(H_\alpha(z)=(z-w)H_\beta(z)\).
