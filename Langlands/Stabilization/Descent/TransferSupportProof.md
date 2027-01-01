# How nonzero transfer detects a corresponding local class

`System.Parameters.transferSupport` proves
[`TransferSupportStatement`](TransferSupport.md). The same local vanishing
argument applies to a class coefficient and to an individual parameter
coefficient. In the parameter case the proof first selects a nonzero
transfer in the norm fibre, since different parameters over one local class
can cancel.

## A class without a correspondent

Fix a term \(e\) and a functional \(d\) supported at \(Q\) in the sense of
`Germs.SupportedAt`. Write \(s\) for the chosen lift of stable tests, \(T\)
for `e.transfer` and \(c\) for the global coefficient. The weighted transfer
acts on an ambient test \(f\) by
\[
  (e.\mathrm{weightedMap}\,d)(f)=c\,(d\circ s)(Tf).
\]

Suppose \(Q\) has no correspondent. By `Germs.empty`, sufficiently near
\(Q\) each regular matching row has empty support. Its support therefore
lies in every set of ambient indices. This gives `RowsNear` with the bottom
filter on the ambient side and `G.near Q` on the endoscopic side. Every
ambient test vanishes along the bottom filter.

The choice of \(T\) in `transferDescent` ensures that it satisfies the
matching rows. By [`RowsNear.transfer_vanishing`](../../Endoscopy/Weighted/OrbitalGermProof.md)
and detection by regular indices, \(Tf\) vanishes near \(Q\). The support
hypothesis puts \(d\circ s\) in the annihilator of these tests. Hence the
displayed value is zero for every \(f\), regardless of \(c\). This proves
`Term.Germs.vanishes`, whose contrapositive gives `Term.Germs.corresponds`.

For each endoscopic term, apply `vanishes` to the supported stable class
coefficient `S.SA (S.child i j) Q`. This supplies the last clause of
`EndoscopicLocalization`. The other clauses come from `LocalDiagrams`.

## A nonzero term over a norm fibre

Write \(N\) for the parameter norm, \(N_V\) for its local version and
\(W\) for the same weighted transfer map throughout the fibre
\(E=\{Y\mid N(Y)=X\}\). Suppose \(W(\sum^{\mathrm f}_{Y\in E}d(Y))\ne 0\).
If \(E\cap\operatorname{supp}(d)\) were infinite, the `finsum` would be
zero, and so would its image. On finite support, additivity lets us move
\(W\) inside the sum. The helper `summand` thus gives \(Y\in E\) with
\(W(d(Y))\ne 0\), even when the fibre itself is infinite.

Surjectivity at the inner occurrence gives a class \(Q\) with
\(\chi'_V(Q)=\operatorname{loc}'_V(Y)\). By hypothesis \(d(Y)\) is supported
there, so `corresponds` gives an ambient class \(O\) corresponding to \(Q\).
The localization square and the inclusion of corresponding classes in
`localFibre` give
\[
 \operatorname{loc}_V(X)
 =\operatorname{loc}_V(N(Y))
 =N_V(\operatorname{loc}'_V(Y))
 =N_V(\chi'_V(Q))=\chi_V(O).
\]
Thus the same \(Y\) witnesses both individual nonvanishing and the claimed
localizations.

The class argument is the support step in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.1.12,
pp. 772–774, especially p. 773. The parameter argument concerns the
classes at \(V\) in VII.3.7, p. 794. `LocalDiagrams` assumes the compatibility
of corresponding classes with the norm used in VII.1.8(i), pp. 765–766.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
