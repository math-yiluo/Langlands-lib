# The spherical line in a fixed isotypic component

`Langlands.Endoscopy.TwistedDiscrete.sphericalFixedTrace` derives
[`SphericalFixedTraceStatement`](TwistedSphericalTrace.md) from the finite-image
trace formula [`fixedTrace`](TwistedFixedTraceProof.md). The calculation
concerns one isotypic component $E$ with irreducible model $W$ and
finite-dimensional space $M$ of bounded intertwiners into $E$. Write $\rho$
for the action on $W$ and $S=W^K=\mathbf C w_0$ for its fixed line, with
$\|w_0\|=1$.

## Normalizing the two actions

For $k\in K$, write $k=\theta(g)$. Then $g\in K$, so covariance gives
\[
\rho(k)Aw_0=\omega(g) A\rho(g)w_0=Aw_0.
\]
Thus $Aw_0=z w_0$ and unitarity gives $|z|=1$. The lemma `phaseOnLine`
takes $c=z^{-1}$. Linearity makes $cA$ the identity on $S$, and evaluating
at $w_0$ proves uniqueness since $Aw_0\ne 0$.

Apply the finite-image formula first to the zero test, whose model image
lies in $S$. This gives an endomorphism $B_0$ of $M$ satisfying
$B_0(T)(w)=U(T(A^{-1}w))$. The reciprocal rescaling in the formula gives
$B=c^{-1}B_0$ with
\[
B(T)(cAw)=U(Tw),\qquad B(T)(w_0)=U(Tw_0).
\]
The second identity follows by taking $w=w_0$. When the formula is applied
to any other test below, the unscaled endomorphism has the same values as
$B_0$ for every $T$ and $w$. Extensionality therefore gives the same $B_0$
and hence a single normalized $B$ for all tests.

## Computing both traces

For an integrable left $K$-invariant test $f$, let $X$ be the integrated
action on the ambient Hilbert space. The restricted orbits are almost
everywhere strongly measurable because projecting the ambient orbits onto
$W$ recovers them. By `compression_integratedIsometricAction`, the compression
$X_W=P_WX\iota_W$ integrates $\rho$ against $f$. The lemma `subgroupTest`
uses `integratedActionLeftTranslation` to obtain, for every $k\in K$,
\[
\rho(k)X_Ww=\int_G f(k^{-1}g)\rho(g)w\,d\mu(g)=X_Ww.
\]
Thus $X_W$ has image in $S$, even when $W$ is infinite dimensional.

Write $a=\langle w_0,X_Ww_0\rangle$. Since the inner product is linear in
the second variable and $w_0$ is a unit vector, $X_Ww_0=a w_0$.
For every endomorphism $L$ fixing $w_0$, `traceOnLine` identifies
$X_W L|_S$, viewed as a map into $S$, with $a\operatorname{id}_S$.
Its trace is $a$ because $\dim S=1$. Taking $L=cA$ and $L=1$ in the
finite-image formula gives trace class for both compressions and yields
\[
\operatorname{tr}(P_E X U\iota_E)=a\operatorname{tr}_M(B),\qquad
\operatorname{tr}(P_E X\iota_E)=a\dim M.
\]

Finally, if $f(g)\ne 0$ implies $g\in K$ almost everywhere, then
$f(g)\rho(g)w_0=f(g)w_0$ almost everywhere. Integrating gives
$X_Ww_0=(\int_G f\,d\mu)w_0$. For mass one this makes $a=1$, so the two
traces are $\operatorname{tr}_M(B)$ and $\dim M$, respectively.
