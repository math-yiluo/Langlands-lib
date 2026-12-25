# Proof of the lifting property of the central projection

`Langlands.Stabilization.Ordinary.Local.centralProjection` proves
`Langlands.Stabilization.Ordinary.Local.CentralProjectionStatement`
(module `Langlands.Stabilization.Ordinary.Local.CentralProjection`).

## Role in Arthur III

In James Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §7, the group \(G\) is defined over a
\(p\)-adic field \(F\). Lemma 7.1, p. 94, reduces Local Theorem 1 to the case
that \(G_{\mathrm{der}}\) is simply connected and \(Z=1\). Its second step,
p. 95, introduces the projection
\[
  f\longmapsto f_\zeta=\int_{Z(F)}\zeta(z)f^z\,dz,\qquad f^z(x)=f(zx),
\]
from \(\mathcal H(G)\) onto \(\mathcal H(G,\zeta)\), and compares the
distributions on the two sides by (7.1)–(7.3), p. 96. The assertions of
Local Theorem 1 for \((Z,\zeta)\) concern every test in
\(\mathcal H(G,\zeta)\), and the comparison reaches each of them because the
projection is onto. The theorem
proves this surjectivity for a locally compact, Hausdorff, totally
disconnected group \(G\) and a closed central subgroup \(Z\) with a Haar
measure \(dz\), where `CentralCharacterTest.average` is the map
\(P_\omega F(x)=\int_Z\omega(z)F(zx)\,dz\). It adds that the lift can be
chosen with \(\operatorname{supp}F\subseteq\operatorname{supp}f\) and with
the same image of the support in \(G/Z\). It does not prove the identities
(7.1)–(7.3) or the first step of the lemma (the passage to a
\(z\)-extension).

## The Lean proof

Let \(q:G\to G/Z\) be the quotient map. The private lemma `compactOpenLift`
chooses a compact open subgroup \(U\) of \(G\) with
`TestFunction.commonCompactOpenBiInvariance` for the empty family of tests.
The open sets \(q(xU)\), \(x\in G\), cover \(G/Z\). A finite subcover of the
compact set \(q(\operatorname{supp}f)\) (`CentralCharacterTest.isCompact_quotientSupport`)
gives finitely many translates \(xU\) whose union \(K\) is compact and open
in \(G\), hence clopen, with \(q(\operatorname{supp}f)\subseteq q(K)\).

Let \(b=1_K\) (`TestFunction.characteristic`) and put
\[
  d(x)=\int_Z b(zx)\,dz .
\]
This is the central average of \(b\) for the trivial character, so \(d\) is
locally constant and \(Z\)-invariant. The private lemma `mass_ne_zero` shows
\(d(x)\neq0\) whenever \(q(x)\in q(K)\): the map \(z\mapsto zx\) is a closed
embedding of \(Z\) in \(G\), because \(Z\) is closed and right translation is a
homeomorphism, so the preimage of \(K\) is compact and open in \(Z\). If
\(y\in K\) and \(yx^{-1}\in Z\), then \(yx^{-1}\) lies in that preimage. A
nonempty open set of finite Haar measure has positive measure, and the
integral of the indicator is this measure.

The lift is \(F=b\,d^{-1}f\). It is locally constant and has compact support
because \(b\) does. Lean sets \(0^{-1}=0\), and \(d\) is nonzero wherever \(f\)
is nonzero. From \(f(zx)=\omega(z)^{-1}f(x)\) and \(d(zx)=d(x)\),
\[
  \omega(z)F(zx)=b(zx)\,d(x)^{-1}f(x).
\]
Integrating over \(Z\) gives \(d(x)d(x)^{-1}f(x)=f(x)\), also when
\(f(x)=0\). Hence \(P_\omega F=f\). The factor \(f\) gives
\(\operatorname{supp}F\subseteq\operatorname{supp}f\), so
\(q(\operatorname{supp}F)\subseteq q(\operatorname{supp}f)\). The reverse
inclusion is `CentralCharacterTest.quotientSupport_average_subset` applied to
\(F\), since \(P_\omega F=f\).

## Scope

The proof uses only the topology of \(G\), Haar measure on \(Z\) and the
properties of `CentralCharacterTest.average` proved in
`Langlands.Representation.Hecke.CentralCharacterTest`. It uses no trace
formula, no global or twisted argument and no induction hypothesis of the
stabilization.
