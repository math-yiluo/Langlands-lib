# The contribution of one endoscopic character

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.8.1, pp. 1242–1243, the right sides in (7) and (8)
are compared one datum at a time. `SharpEndoscopicStatement` treats one
such contribution on the invariant tensor space of `Sharp.TensorSystem`.

`Sharp.EndoscopicCharacter` records an automorphic character of the sharp
group unramified outside \(r\) and a transfer index at each place. The
character extends \(\omega\) and its components agree with the characters
of the local transfer factors. At places of \(r\) outside the ambient
ramification set, the unit is required to have zero transfer to this
index. These hypotheses use the global and local character compatibility
and the ramified unit vanishing of the endoscopic transfer theory
invoked in X.6.1–X.6.2.

For the linear functional \(L\), `FactorsThrough` requires vanishing
when one displayed factor has zero transfer, at levels containing the
ramification sets. This is the local kernel condition satisfied by
evaluation on the transferred test. The statement allows any functional
with this property.

Suppose \(V\) contains the ambient ramification set and satisfies
X.6.3(1). Write \(\alpha\) for the character of the datum and \(f\)
for the pure tensor at \(V\). If \(r\not\subseteq V\), then \(L(f)=0\).
Local conjugation at \(u\in V\) acts on the value by
\(\alpha_u^{-1}\). The projection with \(\chi\in\mathcal C(V)\)
has value \(L(f)\) if \(\alpha=\chi\) and zero otherwise. Consequently
the projected values sum to \(L(f)\), and each is unchanged on inserting
the units projected with \(\chi\) at any new places. The last assertion
also applies to a datum whose ramification is first displayed at the
larger level.
