# Joint heights modulo the closure of central shifts

Arthur, *A stable trace formula I*, §3, pp. 38–39, supplies the ordinary character setting. The application concerns the character terms in the expansion of §6, pp. 88–89, formula (6.6) on p. 89,
\[
 I_M^{\mathcal E}(\phi',f)=\sum_{\pi\in\Pi(M_V^Z,\zeta_V)}
   \Delta_M(\phi',\pi) I_M^{\mathcal E}(\pi,f).
\]
The construction here is an auxiliary disintegration on the level domain. It uses the joint height of the argument of a compact test before projection to the prescribed central character.

Let \(D\) be the level domain, \(K\) the kernel of the tuple of local heights and \(Z\) the level centre. `CentralHeights.kernel` is \(N=\overline{K Z}\), a closed normal subgroup since \(K\) is normal and \(Z\) is central. A continuous complex function on \(D\) is a `HeightWeight` exactly when it is right \(N\)-invariant. Indeed, equal heights give a quotient in \(K\), and the centre commutes with translation. Conversely the two invariances extend from \(K Z\) to its closure by continuity. No closed image assumption on the centre in the height space is needed.

`Stages` records two `MeasuredSection` decompositions, for \(K\) in \(N\) and for \(N\) in \(D\). The labels `Shifts` and `Quotient` use left quotients of the inverse representatives. Fix local kernel Haar measures \(dy_v\), a Haar measure \(dn\) on \(N\) and the level measures. On \(K\) inside \(N\), `innerMeasure` is the pushforward of \(\prod_v dy_v\) by `innerCoordinates`. With Borel structures on the two label spaces and a connected reductive group, `exists_stages` produces both decompositions. Inversion invariance gives right invariance of the level Haar measure. Right invariance on the closed normal subgroup follows from `isMulRightInvariant_closedNormalSubgroup`, so `MeasuredSection.exists_of_normal` applies twice.

For a compactly supported continuous scalar density \(a\), write \(r(x)\) for the representative in \(N\) of the shift label \(x\) and \(d\lambda\) for the inner base measure. At each \(g\in D\), `Stages.iterate` proves integrability of the inner integral in \(x\) and
\[
 \int \left(\int_D a(u)\,d\mathrm{fibreMeasure}_{g r(x)}(u)\right)d\lambda(x)
   =\int_N a(g n)\,dn.
\]
The translate of \(N\) is closed, hence restriction preserves compact support. Apply `MeasuredSection.decompose` on \(N\) and change variables by `innerCoordinates` in the kernel integral. The two pushforwards agree by associativity of multiplication. This calculation fixes the relative normalization even when central elements already lie in the joint kernel.
