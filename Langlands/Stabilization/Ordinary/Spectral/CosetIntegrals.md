# Determining coset integrals by invariant weights

This is a derived integration lemma for comparing ordinary characters on projected tests. The setting of the application is Arthur, *A stable trace formula I*, §3, pp. 38–39, and the character terms of §6, pp. 88–89, in the expansion (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The calculation below is independent of transfer. It lets one test equality of scalar densities averaged over the subgroup of shifts that the weights cannot distinguish.

Let \(G\) be a locally compact topological group with Borel measure \(dg\) finite on compact sets and positive on nonempty open sets. Let \(H\) be a closed subgroup with s-finite left Haar measure \(dh\). Use a `MeasuredSection` with representatives \(s(x)\) and base measure \(d\nu\), so \((x,h)\mapsto s(x)h\) carries \(d\nu\,dh\) to \(dg\). For \(a\in C_c(G,\mathbb C)\), `cosetIntegral` is
\[
 A(g)=\int_H a(gh)\,dh.
\]
Left invariance of \(dh\) gives \(A(gh)=A(g)\). On a compact neighbourhood \(U\) of \(g\) the inner variable can be restricted to the compact set \(H\cap (U^{-1}\operatorname{supp}a)\). This proves continuity by integration with locally uniform compact support.

`decompose` applies Fubini to the pullback of an integrable function. Applied to \(w a\) with \(w\) continuous and right \(H\)-invariant, it gives integrability and
\[
 \int_G w(g)a(g)\,dg=\int w(s(x))A(s(x))\,d\nu(x).
\]
`determine` compares \(a,b\in C_c(G,\mathbb C)\) whose weighted integrals agree for every such \(w\). Take \(w=\overline{A-B}\), where \(B\) is the coset integral of \(b\). Subtraction gives zero integral of \(|A-B|^2\) at the representatives. Equality almost everywhere on the base lifts to equality almost everywhere on \(G\) by right invariance and the measure formula. Continuity and positivity on open sets give equality everywhere.
