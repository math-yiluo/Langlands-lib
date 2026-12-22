# Invariant characters and the ratio of lattice covolumes

`Langlands.Stabilization.Descent.TamagawaLatticeStatement` is the
character and lattice calculation of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.7.14, (7)–(9), pp. 914–915.
Use the identification (8) and write
\[
 A=X^*(G)^{\Gamma_F,\theta},\qquad
 M=X^*(I_\star)^{\Gamma_F}=X^*(S^\theta)^{\Gamma_F},\qquad
 B=X^*(\bar G_\star)^{\Gamma_F}.
\]
The two restriction maps are \(f:A\to M\) and \(r:M\to B\).
The assumptions on \(r\) are those of VII.7.13(1). The argument on
p. 915 using ellipticity supplies injectivity of \(\varphi=r f\).
The outside groups have integral bases indexed by the same finite set.
There is no freeness assumption on \(M\).

In the common real space of VII.7.10, p. 900, let \(L_G=A_{\tilde G,\mathbb Z}\)
and \(L_H=A_{\bar G_\star,\mathbb Z}\). The equivalences `j` and `k`
identify these full lattices with the integral duals of \(A\) and \(B\).
Compatibility means that the dual map \(\varphi^\vee\) represents
the inclusion of \(L_H\) in \(L_G\). Write \(v\) for covolume in any
one additive Haar measure on this space. The conclusions are
\[
 v(L_H)=[B:\varphi(A)]v(L_G),\qquad
 \frac{|\ker r|}{[B:r(M)]}v(L_H)=[M:f(A)]v(L_G).
\]
The second formula is (7), since the fraction is \(x(I_\star)\).
The statement assumes the character identifications, the injectivity
and the dual realizations. It isolates the index calculation from the
cohomological computation of \(d(I_\star,G)\).
