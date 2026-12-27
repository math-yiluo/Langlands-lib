# Uniform bounds for real stable theta maps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.6.1–2, printed pp. 1091–1092, use the same subtraction as
in VIII.2.2. Fix the bottom Levi and choose frames of the measure lines.
Use `StableSystem.stableTheta` from `StableTheta` with the ordinary row
\(\theta\) equal in turn to \(\theta^{\rm rat}\),
\({}^c\theta^{\rm rat}\) and \({}^c\theta\), and `pst` the projection of
the almost compact orbital quotient of the bottom Levi onto its stable
quotient. In each case this defines the corresponding real stable map by

\[
 S\theta^G(f)=p^{\rm st}\theta^G(f)
 -\sum_{s\ne1}i_M(G,G'(s)) S\theta^{G'(s)}(f^{G'(s)}).
\]

Here the proper parameters and their transfers are those of the given
`StableSystem`. Its `subtract` evaluates the smaller terms using lifts.
`RealStableBoundsStatement` assumes descent through the stable projection
at strictly smaller dimensions. Thus the transferred stable classes may
be evaluated on any representatives. Descent at \(G\) itself is a
separate assertion of IX.6.1, proved in the source in IX.7.3.

For a finite set \(\Omega\) of compact types, \(T_G(\Omega)\) is the
submodule of ordinary classes of these types. `StableTransferTypes`
requires that transfers of this whole submodule admit representatives in
a single such submodule at each smaller group. The predicate \(P\)
selects groups closed under passage to these smaller groups.

* `RowBound` for an increasing family of submodules \(L_b\) means that
  one \(b\) bounds the images of all classes in \(T_G(\Omega)\). If the
  indices admit binary suprema and the projected ordinary rows have this
  property throughout \(P\), then the stable row has it at \(G\in P\).
  Taking finite sets of bottom Levi types ordered by inclusion gives
  remark (2) of IX.6.1.
* For IX.6.2 take the compact rational row with the bottom Levi proper
  throughout \(P\). Let \(Y(\pi,\nu,X)\) be the shifted height evaluations
  on stable classes, with \(\pi\) running over the elliptic parameters.
  Assume the chamber cancellation of IX.5.10 on the projected ordinary
  rows, uniform for prescribed types. Then for each \(\Omega\) there is
  one threshold \(b\) such that
  \(\sum_S\omega_S(X)Y(\pi,\nu_S,X)(S\theta^G(f))=0\) for all
  \(f\in T_G(\Omega)\), all \(\pi,X\) and all `DeepContours` of depth
  \(b\). The shifted linear evaluations are inputs. This assertion
  concerns cancellation and does not construct meromorphic continuation.
