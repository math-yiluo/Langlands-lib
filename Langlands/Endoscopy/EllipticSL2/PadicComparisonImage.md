# Simultaneous elliptic transfer with all continuous auxiliary twists

Take finitely many nonsquares $d_i$ representing distinct square classes over a p-adic field $F$. Use $E_i=F[\sqrt{d_i}]$, the norm-one tori $T_i$, a common Haar measure on $\mathrm{SL}_2(F)$, a Haar measure on each $T_i$, and the additive characters and pinning parameters of [PadicComparison](PadicComparison.md) for each index. This is a consequence of the elliptic transfer formulas in the coordinates of Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, §§2.2, 2.5 and Example 3.37, with the comparison convention of his *Covers of reductive groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.

For a genuine test $G_i$ on the root cover, `auxiliaryFamily` collects its [comparison images](ComparisonTests.md) at **every** continuous character $\rho$ of $E_i^\times$. A family of auxiliary tests $A_{i,\rho}$ equals this image exactly when
\[
 A_{i,\rho}(y)=G_i(q)\,\mu_{i,\rho}(y,q)
 \qquad\text{whenever } y/\bar y=\pi_i(q),
\]
with $\mu_{i,\rho}$ given by `auxiliaryMu`. The forward implication is the comparison formula. The reverse follows by evaluating on the canonical section of the fibre product over $E_i^\times$.

`exists_padicComparison_fixed_regular_iff` prescribes all the $G_i$ and $A_{i,\rho}$ simultaneously. Given an initial group test $f_0$, a single Schwartz–Bruhat function $f$ on $\mathrm{SL}_2(F)$ realizes those transfers and has the same regular stable integrals as $f_0$ in the sense of [PadicRegular](PadicRegular.md) if and only if

* each $G_i$ is invariant under inversion on the root cover, and
* the displayed comparison holds for every index, character and pair of lifts.

Only the torus index set needs to be finite. To prove this, descend $G_i$ through the inverse of `genuineTestsEquiv`. The equation for genuine transfer becomes `AllPadicTransfers` for the descended test. Once that equation holds, the auxiliary equations are precisely equality with `auxiliaryFamily`. The ordinary simultaneous theorem now gives the result, since inversion invariance descends and lifts along `genuineTestsEquiv`.
