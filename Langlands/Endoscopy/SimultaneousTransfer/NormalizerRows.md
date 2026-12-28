# Normalizers on all regular Levi rows

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. I, I.3.1, p. 57, use the action of a rational normalizer element
\(n\) on tests by \(f(y)\mapsto\omega(n)f(n^{-1}yn)\). In comparing
Levi matching sums as in I.4.12, (1) and (2), p. 97, one needs to know
how individual rows transform, including rows that may be singular in the
ambient group. The following is a derived change of variables for the
measures of `SourceLevi`.

For any regular Levi row \(q\), `regularRow n q` is the row \(r=n^{-1}qn\)
in twisted coordinates. The chart isomorphism associated to \(n^{-1}\)
identifies the square roots of the discriminants and transports the
representing centralizer model. Its group map therefore identifies the
rational points of the neutral components. Equivariance identifies the
full rational centralizers too. Their relative indices agree by
`regularRow_index`.

Write \(e\) for the resulting isomorphism of the neutral groups on rational
points. For their Haar measures choose \(c>0\) with
\(dh_r=c\,e_*dh_q\). The Levi group automorphism preserves its Haar
measure, so the induced homeomorphism of left quotients pushes the measure
at \(q\) to \(c\) times the measure at \(r\), by compatibility of quotient
measures. `RegularVolume n q` tests equality of the neutral Haar measures
under transport on one compact set of positive volume. This suffices to take
\(c=1\), by Haar uniqueness. On rows regular also in the ambient space the
volume condition follows from ambient coherence (`regularVolume_common`).

The two centralizers satisfy the character kernel condition simultaneously.
When it fails both weighted integrands vanish. Otherwise equivariance and
invariance of the Levi character give the pointwise change of variables.
Thus `regularRow_orbital` gives a single such \(c\) for all tests. In
characteristic zero with ambient coherence, `regularRow_eval_scale` passes
to the orbital quotient by choosing representatives. In formulas,
\[
  I_q(n f)=\omega(n)c\, I_r(f).
\]
`regularRow_eval` specializes to the volume condition. The positive scale
alone suffices to transfer vanishing at a row.
