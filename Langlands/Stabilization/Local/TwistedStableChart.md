# Compactness on the projected height chart

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.2, p. 958, cutoffs for auxiliary almost compact classes
use the base height. VIII.4.2, pp. 972–973, deduces compactness from the
stable link on the kernel of the stable projection.

Fix an auxiliary Levi \(Y\), with projection \(\pi:J(F)\to H(F)\).
Use the chart `lowerHeight` on \(J(F)\) with height \(H_\theta\circ\pi\).
Assume the surjective test projection of the local auxiliary theory,
vol. 1, II.1.10(4), p. 214, in the central coordinates of a tower
over \(Y\). Its formula is
\[
 P f(x)=\int f(i(z)x)\chi(z)\,dz .
\]

`TwistedStableChartStatement` first constructs an orbital chart \(O\)
on compact tests of \(J(F)\) with the stable Haar frame of \(Y\).
Its form at a regular point \(p\) is \(SO_p(Pf)\) and its height is
\(H_\theta(\pi p)\). The compact quotient of this chart is linearly
isomorphic to the stable quotient of the character tests by
\([f]\mapsto[Pf]\).

For every such chart, consider the [measured subtraction](TwistedSubtraction.md)
at a node \(i\) with ordinary input \(f\). Suppose an almost compact
class \(x\) of the chart has regular orbital values
\[
 O_p(x)=U_i(\delta_p)(f),
\]
where \(\delta_p\) is the stable orbital evaluation of \(Y\) and \(U\)
denotes the subtraction on ordinary classes. Then for some finite set
of base heights \(E\),
\[
 x = O.\mathrm{ofCompact}\left(\sum_{a\in E} O.\mathrm{component}(a,x)\right).
\]
The hypothesis isolates the equality used in VIII.4.2 after the higher
Levi terms vanish. This conclusion concerns the almost compact quotient
constructed from upper tests with compact projected height slices.
Only the compact quotient is identified here with the corresponding
auxiliary test quotient.
