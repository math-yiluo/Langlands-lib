# Exceptional heights in the local character comparison

The motivating expansion is Arthur, *A stable trace formula I*, §6, pp. 88–89, (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The ordinary character setting is that of §3, pp. 38–39. This is a derived step concerning the local tests in `ProbeColumns`. It treats exceptional sets in the hypotheses of that comparison. It does not establish the character identities or (6.6).

## A fixed tensor

Fix an algebraic tensor $q$ in the finite product of complex test spaces $M_w$, a bijection $e$ of slots with places, a finite row of coefficients and local unitary models, and a continuous compactly supported test $f$ on a level domain. Let $x$ range over a measured space and let $s(x)$ be a point of the level domain. Use the Haar measures $dy_v$ on the local height kernels and the slice $y\mapsto f(s(x)y)$ of `Probed`.

Given linear forms $a_{x,w}$ and scalar functions $b_{x,w}$ on $M_w$, suppose that for each $w$ and each $z\in M_w$,
\[
 a_{x,w}(z)=b_{x,w}(z)\qquad\text{for almost every }x.
\]
Suppose also that for almost every $x$ there are linear forms $c_w$ agreeing with $b_{x,w}$ on every test and satisfying `Probed` at $s(x)$ with the specified tensor and row. Then `Probed.of_ae` gives `Probed` for $a_{x,w}$ for almost every $x$.

Indeed, tensor induction gives a conull set on which, for every such $c$ and **every** family of linear forms $l$,
\[
 \operatorname{evaluate}\big((l_w+a_{x,w}-c_w)_w,q\big)=\operatorname{evaluate}(l,q).
\]
For a scalar multiple of a pure tensor only its finitely many factors enter, and addition intersects two conull sets. Add $a_{x,w}-c_w$ to each input probe. This changes the limit to $a_{x,w}$ while preserving the matching equation for every independent choice of probe indices. The output probes and their bounds are unchanged.

## From regular densities

`RegularDensity.form` integrates a linear test lift $t$ against the pullback of a regular density. It is linear because the continuous weighted forms converge on each test by `RegularDensity.tendsto_test` and limits are unique.

`ClassMatch.probed_ae` uses height-dependent lifts $t_{x,w}$, parameters $p_{x,w},P_{x,i,v}$ and densities $D_{x,v}$. Keep the input measures $dx_w$ fixed, sigma-finite and finite on compact sets, on Hausdorff spaces with their Borel measurable structures. Take
\[
 b_{x,w}(z)=\int t_{x,w}(z)(y)D_{x,e(w)}(p_{x,w}(y))\,dx_w(y).
\]
Assume almost everywhere the continuous weight comparison `ClassMatch`, local integrability and conull regularity (`Good`) on both sides, and the output trace identities for all row entries, places and fixed remaining coordinates. Each output trace is that of `atPlace` and equals the integral of the corresponding slice against $D_{x,v}\circ P_{x,i,v}$ using $dy_v$. Apply `ClassMatch.probed` to the integral forms at each such height, then `Probed.of_ae`. The identification of $a_{x,w}$ with the displayed integral is required almost everywhere separately for each $z$. No countability condition on $M_w$ enters.
