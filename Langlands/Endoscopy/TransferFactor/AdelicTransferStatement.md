# Global matching of ordinary orbital integrals

`Global.Adelic.MatchingStatement` formulates the argument of Langlands
and Shelstad, *On the definition of transfer factors* (1987), §6.1,
(6.1.1)–(6.1.4) for a strongly \(G\)-regular rational \(\gamma_H\) in
the adelic image range. Fix \(f=\bigotimes_v f_v\) and a finite set
\(S\) containing the infinite places. At \(v\in S\) choose matching
tests \(g_v\), and extend them by hyperspecial units to \(t=f^H\) as in
[`AdelicTransfer`](AdelicTransfer.md). Both families have good data
off \(S\), including volume one for the hyperspecial levels.

The assertion includes matching at every place and matching in the
restricted tensor spaces, with the joint archimedean test formed from
the given individual factors. It also asserts the following chain of
equalities, with both adelic sums finitely supported and both products
convergent in the sense of `HasProd`.
\[
\begin{aligned}
 \sum_{[\delta]}\Delta_{\mathbb A}(\gamma_H,\delta)\Phi_{\mathbb A}(\delta,f)
 &= \prod_v\sum_{[\delta_v]}
       \Delta_v(\gamma_H,\delta_v)\Phi_v(\delta_v,f_v)\\
 &= \prod_v\Phi_v^{\rm st}(\gamma_H,t_v)\\
 &= \sum_{[\eta]}\Phi_{\mathbb A}(\eta,t)
  = \Phi_{\mathbb A}^{\rm st}(\gamma_H,t).
\end{aligned}
\]
Here `C` indexes the adelic source classes with `IsAdelicImage` for
\(\gamma_H\), and `D` indexes the adelic target classes everywhere locally
geometrically conjugate to the diagonal \(\gamma_H\). The local regular
rows \(q_v\) are required to represent the components of this same rational
point. In particular the last sum is the definition of the stable integral
in (6.1.4). `UnitSupport` supplies a representative on each side, so the
statement concerns the nonempty image case of that formula.

## Inputs and normalizations

* The local orbital matching theory in
  [`Global.PlaceMatching`](../Global/PlaceMatching.md) supplies
  `PlaceMatching.LocalMatch` on \(S\) as a hypothesis on the chosen
  tests. The unramified fundamental lemma (Ngô) is the explicit premise
  `PlaceMatching.FundamentalLemma S` of that same module, for the two
  unit tests at every finite place outside \(S\).
* The transfer factor theory in [`Global`](Global.md) supplies `deltaA`.
  The product formula input on every adelic image is
  `HasFiniteProduct` from [`RootProductStatement`](RootProductStatement.md).
  It combines \(\Delta_v=1\) almost everywhere, (6.1.2), with
  \(\prod_v\Delta_v=\Delta_{\mathbb A}\), (6.1.3). The compatibility
  hypothesis identifies these local factors on each conjugacy class with
  `LocalLocus.Factors.full` in
  [`Global.LocalMatching`](../Global/LocalMatching.md). It multiplies
  the coefficient in normalized orbital coordinates by the source
  discriminant weight and divides by the target weight. Thus the integrals
  here are the ordinary ones, with the discriminant ratio in \(\Delta_v\).
* The class data, `Classes.LocalGlobal`, `Classes.UnitSupport` and
  `Classes.OrbitalProduct` are the geometric, support and individual
  integration hypotheses specified in [`AdelicTransfer`](AdelicTransfer.md).
  For the LS application the quotient measures are the compatible
  unnormalized Tamagawa measures of §6.1. `OrbitalProduct` requires the
  ordinary integral formula separately on each orbit. Passage to products
  of class sums is part of the conclusion.
