# Chamber cancellation on a fixed set of compact types

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.10, printed pp. 1080–1081, proposition and remark, and the compact case used in IX.5.14, p. 1085. Use the normalization of IX.5.8–9, pp. 1079–1080, in fixed Haar frames.

Fix the bottom Levi $M$ of a finite Levi order. Take `C.cφ` to be the compact array, `φ` the rational leading row with values in $V=I_{ac}(\tilde M(\mathbb R),\omega,K^M)$, and `j` the compact inclusion. Thus `rationalTheta C φ` on tests gives $T={}^c\theta^{rat}$. On the diagonal the leading row is inclusion after projection. `Rep` indexes elliptic tempered characters of $M$.

In the application `B π μ X` reads the shifted height coefficient

$$I^M(\pi,\mu,X,v)=\int_{\mu+i\mathcal A_M^*}I^M(\pi,\lambda,v)e^{-\langle\lambda,X\rangle}\,d\lambda.$$

Use inner product coordinates $\lambda=\mu+2\pi i t$ with self-dual measure in $t$. For each shift use a linear extension from the subspace where the integral is regular. The statement is about such linear evaluations and assumes the analytic input on the leading and compact terms. It does not construct meromorphic continuation. A value assigned at a pole has no stated integral interpretation. The positive transform `heightHat` has phase $+2\pi i\langle X,t\rangle$.

`DeepContours b ν` requires all positive root pairings in each chamber to exceed $b$, using the root vectors for the positive coroot rays. For each $b$ there is such a family. `chamberRead` is

$$D_{\nu,X}(v)=\sum_{P\in\mathcal P(M)}\omega_P(X)B(\pi,\nu_P,X)(v).$$

`ChamberCancellationStatement` has the following inputs.

* `Chamber.IsPartition ω` and shift independence on compact classes. The unshifted compact height functions are continuous and integrable with integrable Fourier transform (`InvertibleHeight`).
* A uniform type bound on each proper compact term. For tests of types $\Omega$ its values have representatives in a single space of lower types.
* The leading character identity of IX.5.8 on elliptic characters and all their unitary twists. For each $G>M$ and fixed $\Omega$, at all sufficiently large depths and on every such contour, $X\mapsto D_{\nu,X}(\phi^G_M f)$ satisfies `InvertibleHeight` and has the same positive transform as $X\mapsto B(\pi,0,X)(j({}^c\phi^G_M f))$. Uniformity of the depth here is the polar bound input of IX.5.2 (5) as used in the remark of IX.5.10.
* At the ambient $G>M$ in the conclusion, lower quotient rows evaluated on the class of any test agree with the subtraction on that test.

For each $\Omega$, at all sufficiently large depths and on every such contour,

$$D_{\nu,X}(T^G_M f)=0$$

simultaneously for **every** $\pi$, test $f$ of those types and height $X$. When $T^G_M f=j(q)$, all $B(\pi,0,X)(j(q))$ vanish. No descent hypothesis at $G$ enters these conclusions.
