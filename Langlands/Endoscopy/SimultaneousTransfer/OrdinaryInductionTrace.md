# Character of smooth normalized induction

`ParabolicChart.OrdinaryInductionTraceStatement` states the ordinary van Dijk
formula for `Aubert.General.normalizedInductionFunctor`. It is the ordinary
induction character evaluation used when comparing transfer and induction
in Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, pp. 946–948, in the derivation of (A.1).
The formulation for general subgroups and measures is internal.

Let $G$ be a second countable, Hausdorff, totally disconnected locally compact
nonarchimedean group with its Borel structure. Let $P=M U$ be a semidirect
product of subgroups, $M$ locally compact and $U$ closed. Assume the inner
modulus of $U$ is trivial (`IsUnimodularModulus`). In particular, the
normalizing character of $P$ defined by conjugation on $U$ factors through
its projection to $M$.

Use a `ParabolicChart` with trivial twists, both embeddings given by inclusion
of $M$ and radical $U$. Under its Iwasawa hypothesis the product of the chosen
Haar measures $dm\,du\,dk$ pushes forward to $dg$ by multiplication. Assume the
chart root equals the square root $d$ of the Haar modulus of the Levi action
on $U$. For a test $f$ on $G$ take a test $\varphi$ on $M$ satisfying
\[
 \varphi(m)=d(m)\int_{U\times K}f(k^{-1}muk)\,du\,dk.
\]
This is `C.constant 1 f`, for which `C.constantTest` supplies a test function.

For a smooth complex representation $\sigma$ of $M$, assume that $\sigma$
and its normalized induction $\pi$ are admissible. The conclusion is
\[
  \operatorname{tr}\pi(f)=\operatorname{tr}\sigma(\varphi).
\]
The distributions use $dg$ and $dm$ respectively. The module states the
formula without restricting $\sigma$ to irreducible representations, so it
also applies to admissible Jacquet modules.
