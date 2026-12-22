# Lifting reflections by a centralizer test

This group-theoretic reduction supplies a criterion for `WeylCup.ofSimple`
in the comparison of the local pairings in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* I, I.6.3(13).

For a surjection \(p:E\to H\) and a family \(a_i\) in \(H\), suppose
each \(a_i\) has an involutive lift commuting with the full inverse
image of its centralizer. Choose one index per conjugacy class represented
in the family and transport the corresponding lift by conjugation.
If \(p(e)a_i=a_jp(e)\), the two transports to \(j\), one via \(i\)
using \(e\) and the other direct, differ by an element over the centralizer
of the chosen representative. Thus `ReflectionLift.exists_of_centralizer`
produces lifts \(s_i\) with \(es_i=s_je\) for every such \(e\).

`ReflectionLift.liftable` proves all Coxeter relations for these choices.
For involutions \(x,y\), put \(z=xy\). Induction gives \(z^nxz^n=x\).
Consequently
\[
 z^{2n}=1\ \Longleftrightarrow\ z^nx=xz^n,\qquad
 z^{2n+1}=1\ \Longleftrightarrow\ z^nx=yz^n .
\]
In each parity the right side lifts by the transport property, so the
left side lifts too.

In the extension defined by a two-cocycle \(f\), let \(s\) be a reflection
acting trivially on the coefficients. `LocalLift` asks for \(a\) with
\[
 a^2 f(s,s)=f(1,1)^{-1},\qquad
 g(a) f(g,s)=a f(s,g)\quad(gs=sg).
\]
These equations make \((s,a)\) the required involution commuting with
all lifts over the centralizer. When the reference action permutes the
simple reflections compatibly with conjugation, `exists_splitting` uses
transport once more for reference equivariance. This gives the splitting
needed in `WeylCup.Splitting.coboundary`.
