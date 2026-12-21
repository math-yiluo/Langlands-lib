# Principal induction from geometric restriction

`PrincipalGeometricInductionStatement` gives sufficient geometric
hypotheses for the normalized induction step in Xu, *On Mœglin's
parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*,
Appendix A, pp. 946–950, in the proof of (A.1). The criterion combines
[principal orbital descent](LocalPrincipalDescent.md) with the
[Levi bifactor criterion](../SimultaneousTransfer/LeviBifactor.md)
for the factor comparison of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3, p. 60.

## Geometric hypotheses

The ambient rows of the [principal data](LocalPrincipalData.md) present the
matching relation of the packet system in the sense of
[`PresentsRows`](SwapPrincipal.md). For every stable cut and every relevant
Weyl label, `FactorDescent` compares each selected Levi row $R$ with some
ambient row $S$. `Row.Restricts` requires bijections of source and target
orbits separately. Each image orbit extends the corresponding Levi orbit
with compatible point, centralizer, Haar measure, Jacobian and discriminant
as in `Descent.Extends`.

Write $e$ for the source bijection. `Row.Factors` requires that the two
systems of coefficients have relative factors given by bifactors on
their source sets. Here the underlying field is the field of the GL
comparison. The discriminants enter the orbital integrals, so the
bifactors omit $\Delta_{IV}$. The root data must satisfy `RootRestriction`
at $(x,e(x))$, and the two complexes with their pairings and cycles must
satisfy `PairingRestriction` at every two such pairs. On a nonempty source
one pair must have equal absolute factors. This fixes the scalar which
relative factors alone cannot determine. A row with empty source needs
no base value.

For an application the chosen rows must realize the corresponding stable
and twisted rational orbits, and the bifactors must be constructed from
the endoscopic data. The statement does not construct these objects or
assert the geometric hypotheses for arbitrary charts.

## Induction

Assume also second countability of the connected classical group,
involutivity of the GL twist and unimodularity of the ordinary radicals
at standard labels. The conclusion `A.Induction` is the following
implication at each stable cut $s$ and each finite virtual character $v$.
Suppose the twisted Jacquet trace is the sum of the ordinary Jacquet
characters of $v$ on all systems of matching Levi tests. Then on every
matching ambient pair $(f,t)$,

$$
  \mathrm{cutTerm}_s(f)=
  \sum_{b\in\operatorname{weyl}(s)}
    \mathrm{termSum}_{\operatorname{project}(s,b)}(v)(t|_{G^\circ}).
$$

This is an unsigned formula. The alternating signs enter only in the
subsequent Aubert sum.
