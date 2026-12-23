# Strongly regular distributions on real auxiliary spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), V.1.4, pp. 477–479, use stable combinations of orbital integrals
in (2) and geometric distributions in (3), including auxiliary extensions
with prescribed central character. `RealStableRegularStatement` gives a
continuity and support result for the strongly regular generators in that
setting. The estimate below is derived for the topology of `ArchTest`.

Use the measures of `RealStable` and the normalization of `ArchIntegrals`
for I.2.4, pp. 34–35. For a projection \(\pi:J\to H\), the individual form is
\[
 I_q(f)=|D^{\tilde H}(\pi q)|^{1/2}
  \int_{J_q(\mathbb R)\backslash J(\mathbb R)}
    f(x^{-1}q\varphi(x))\,d\dot x.
\]
The quotient uses the full stabilizer upstairs, with trivial orbital
character. The test has inverse central character and compact support
modulo the kernel. `realAuxiliary` is the invariant quotient for these
individual forms. The stable form is \(S_p=\sum_q I_q\), with one term
for each rational orbit represented in `Y.T p`. The discriminant in each
term is evaluated downstairs.

For every compact \(K\) downstairs and every strongly regular \(p\),
there exist a compact \(L\) upstairs and a constant \(c\ge 0\) with
\[
 |I_p(f)|\le c\sup_{x\in L}|f(x)|
 \qquad (\operatorname{supp}f\subset\pi^{-1}K).
\]
Lean uses the empty word of derivatives on \(L\) for the supremum norm.
The convergence input `Y.k` is the absolute integrability of the individual
orbits on auxiliary tests.

The statement gives continuity of the individual evaluation on its
quotient and realizes the stable evaluation as a continuous distribution
on `Y.SI` supported on `realStableOrbits`, the indicated union of rational
orbits upstairs. If this union lies over the prescribed semisimple support
\(U\) in the sense of `Y.locus`, the evaluation lies in `Y.stableOver U`.
Its pullback to the invariant quotient also has finite rational orbit
support downstairs and lies in `ArchIntegrals.auxiliaryOver` for \(U\).
