# Left translation between quotients by conjugate subgroups

`Langlands.QuotientIntegration.conjugateMeasure` proves
[`ConjugateMeasureStatement`](QuotientConjugate.md). The left quotient in
Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7),
§1.7, p. 16, motivates this change of variables. The proof starts with a
compatible measure \(\nu\) on \(H\backslash G\) and an isomorphism
\(e:H\to J\) given by conjugation by \(r\), carrying \(dt\) to \(dt'\).

Surjectivity of \(e\) gives the reverse implication in
\(a\in H\iff rar^{-1}\in J\). Applying this equivalence to \(a=yx^{-1}\)
shows that left translation \(L_r\) respects and reflects the coset relation.
Thus `Homeomorph.Quotient.congr` gives a homeomorphism
\(q(Hx)=Jrx\). Its pushforward \(q_*\nu\) is nonzero and regular. Since
\(q(Hxg)=J(rx)g\), the pushforward is also invariant under right translation.

Changing variables by \(e\) gives the identity of subgroup averages
\[
\int_J f(b r x)\,dt'(b)
  = \int_H f(r a x)\,dt(a).
\]
For a continuous compactly supported \(f\), the right side is the average of
\(f\circ L_r\), which is again a continuous compactly supported test function.
Compatibility on the source gives integrability of this average on
\(H\backslash G\). Pullback by \(q\) therefore gives integrability of the
\(J\)-average for \(q_*\nu\). The same identity reduces the quotient integral
to \(\int_G f\circ L_r\,dg\), equal to \(\int_G f\,dg\) by left invariance.
This proves all five fields of [`IsCompatible`](QuotientMeasure.md).

Finally, \(J\) is closed and its right invariant Haar measure \(dt'\) is finite
on compact sets and positive on open sets. Hence
[`IsCompatible.unique`](QuotientCompatibleScaling.md) identifies \(q_*\nu\)
with every quotient measure compatible with \(dg\) and \(dt'\).
