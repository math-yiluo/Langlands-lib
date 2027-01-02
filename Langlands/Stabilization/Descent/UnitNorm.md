# Testing integral characters by norms of units

This is an arithmetic ingredient for the unramified character comparison
in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.5, p. 847. It concerns the integral tensors associated with
an unramified splitting extension.

Let \(E/F\) be a finite Galois extension of number fields and \(w\mid v\)
a finite place with ramification index one. Write \(G=\operatorname{Gal}(E_w/F_v)\)
and \(U=\mathcal O_{E_w}^{\times}\), regarded as an additive module.
For any \(G\)-module \(D\) free over the integers, put \(T=U\otimes D\).
`UnitNorm.normEquiv` identifies \(T_G\) with \(T^G\) by the group norm.
`UnitNorm.probe` at \(m\in D\) sends \(a\in U\) to \(N(a\otimes m)\).
`UnitNorm.character_iff` says that a homomorphism on \(T^G\) is trivial
if and only if it is trivial on these elements for every \(a,m\).

The argument extends the positive-degree calculation in
`Stabilization.Elliptic.AdelicTorusUnits`. A fixed uniformizer gives a
retraction from \(E_w^\times\) to \(U\), and \(H^2(G,U)=0\).
Include a Tate class of \(U\otimes D\) of degree \(n\) into the
cohomology with coefficients in \(E_w^\times\otimes D\).
The free tensor cup theorem writes its image as the local fundamental
class cupped with a class of degree \(n-2\). Projecting back kills the
fundamental class by naturality. This proves vanishing for every integer
\(n\), in particular for both degrees adjacent to the norm. Finally,
surjectivity expresses an invariant tensor as a norm, and tensor
induction reduces the character calculation to pure tensors.
