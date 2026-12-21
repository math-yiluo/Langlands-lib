# The elliptic orbital difference

In `Langlands.Endoscopy.EllipticSL2`, let $E=F(\eta)$, $\eta^2=d$ nonsquare,
$z=a+b\eta$ of norm one with $b\ne0$, and $u\in F^\times$ a nonnorm.
This implements the two orbital integrals in T. Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, including (2.5.1),
with the [factor](Factors.md) of Example 3.37, pp. 74–75
(`singapore-endoscopy-beyond-2024`, PDF pp. 71–72 and 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Under [LocalClasses](Local.md), `exists_nonNorm` lifts $-1$ through the
norm quotient isomorphism. For **any** such $u$, `orbitRep` takes `false`
to $\delta_0=M_d(z)$ and `true` to $\delta_1=\operatorname{diag}(u,1)
\delta_0\operatorname{diag}(u,1)^{-1}$. The local dichotomy applied to
$\delta_1$ separates the classes. Applied to an arbitrary point in the trace
fibre it shows they exhaust `matrixClasses z`, the quotient by rational
conjugacy. This proves `orbitEquiv`. The upper right entry divided by $b$
is $1$ or $u$, giving `orbitRep_sign`.

For $G=\mathrm{SL}_2(F)$ let $C_i=G_{\delta_i}$. `OrbitMeasures` supplies
one measure $\nu_i$ on each Borel left quotient $C_i\backslash G$.
`orbitValue` uses `Langlands.TraceFormula.orbitalIntegral`, so
$$
 O_i(f)=\int_{C_i\backslash G}f(x^{-1}\delta_i x)\,d\nu_i(x),\qquad
 \texttt{orbitSum}(w)=\sum_{i=0,1}w(\delta_i)O_i(f).
$$
`CompatibleOrbits` specifies a Haar measure on $G$ and, for each $i$, a
right invariant Haar measure on $C_i$ compatible with the quotient measure
in the sense of `Langlands.QuotientIntegration.IsCompatible`. It requires
the pushforward to $G$ of this centralizer measure to equal the pushforward
of one common supplied torus measure under $w\mapsto\texttt{orbitRep}(w,u,i)$,
with the latter map measurable. `PairIntegrable` requires integrability
of both quotient functions.

The finite sum computations hold even with total Bochner integrals and
arbitrary quotient measures. `orbitSum_classSign` gives `orbitalDifference`,
$O_0(f)-O_1(f)$, by the two signs. Both representatives match $z$, so
`orbitSum_factor` gives
$$
 L\,\kappa(b)\sqrt{v(4db^2)}\,(O_0(f)-O_1(f)).
$$
Here $L$ is the parameter for the $\lambda$-factor. The change to (2.5.1)
is the $\kappa(2)$ correction explained in [Factors](Factors.md). Existence
of compatible measures, convergence and independence of their transport
are separate analytic questions.
