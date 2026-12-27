# The real stable compact integral

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.6.5, printed p. 1094, defines in the quasi-split inner case
\[
 {}^cS_{\tilde M}^{\tilde G}(\delta,f)
 ={}^cI_{\tilde M}^{\tilde G}(\delta,f)
  -\sum_{s\ne 1} i_{\tilde M}(\tilde G,G'(s))
      {}^cS_M^{G'(s)}(\delta,f^{G'(s)}).
\]
Fix a real twisted Levi `M` and the common orbital span `D` in its
smooth test dual. For the formula one takes $\delta$ in the stable part
of this span with the dual Haar line. The operations on representatives
make sense on the whole span.

`RealIntegralNode` supplies an interval of real Levi data for one ambient
group, its compact constant term system, and `WeightedAmbient` data at
each Levi above `M`. It assumes the common span identifications and
existence and uniqueness of the pairings with the prescribed real
weighted integral values. `onTest` uses `realCompactIntegral` of IX.5.13
at the top of this interval. It uses the fixed bottom Haar measure
`M.D.dg`, the ambient measures of the weighted data and the orbital
generator normalization of `WeightedAmbient.Evaluates`. The input
quotients use `RealLevi.tests`, the regular orbital forms on compact
tests with finite translates.

`realIntegralRow` evaluates on linear representatives. `realStableIntegral`
uses `StableSystem.stableIntegral`, with the proper elliptic parameters,
Levi indices and matching transfers of the system. `RealStableIntegralStatement`
uses `RealCompactIntegralStatement` and assumes the support bound for
each original weighted integral and ordinary descent of the compact
variant (IX.5.13 (2), proved in the source in IX.5.14). The displayed
formula then holds for any representatives of the transfers whenever
the indicated distribution gives descent in the smaller groups.

The statement also gives linearity in $\delta$ for fixed input and
the compactness property IX.5.13 (3) on representatives. For each input
class there is a compact $C\subset\tilde M(\mathbb R)$ such that the value
vanishes when the distributional support misses the union of all twisted
conjugates of $C$. Descent of the resulting form to stable classes at
the given group is the separate assertion proved in IX.7.3 of the source.
