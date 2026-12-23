# The ambient class on a Levi

`Langlands.Endoscopy.MW.CenterCocycleStatement` gives the cocycle
restriction, normalization and uniqueness of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.2
(1)–(2), p. 58, in the matrix model of `Langlands.Endoscopy.Data.Basic`.

Let the smaller L-group be a `DualSubgroup` with dual group
\(\widehat M\subseteq\widehat G\). Write \(Z_M,Z_G\) for the two
centers. A `LeviCenterChart` identifies both centers in one embedded
dual torus via the coroot equations of a `StandardLevi`. The smaller
L-group projects onto \(W\). The action of its lifts on \(Z_M\) is
given by the based action through a specified quotient \(W\to\Gamma\).
The theorem assumes \(\Gamma\) finite. This is an assertion for a
given chart.

An ambient central cocycle is a Levi central cocycle, and every Levi
central cocycle with values in \(Z_G\) is an ambient central cocycle.
Two \(Z_G\)-valued functions are cohomologous in the sense of
`Data.Cohomologous` exactly when they are cohomologous after passage
to \(Z_M\). In particular restriction on continuous cocycle classes
is injective.

Let \(a\) be an ambient cocycle. For a Levi `EndoscopicDatum` with
class represented by \(a\), write \(\mathcal M'\) for its subgroup
and \(\widetilde\zeta\) for its twisted element. There is \(z\in Z_M\)
such that \(s=z\widetilde\zeta\) satisfies
\[
 s x s^{-1}=a(w)x\qquad ((x,w)\in\mathcal M').
\]
For \(t\in Z_M\), the individual commutators
\((ts)x(ts)^{-1}x^{-1}\) all lie in \(Z_G\) exactly when
\(t\in Z_M^W Z_G\). The fixed subgroup here is `DualSubgroup.fixedCenter`.
Thus the permitted translates of \(\widetilde\zeta\) form one coset.
