# The Tamagawa expression for the degree-one index

`Langlands.Stabilization.Descent.TamagawaIndexStatement` combines the
calculations in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.14, pp. 910–915, with the definition of
\(C(\widetilde G)\) in VII.5.8, p. 830.

## Characters and components

Use a `TwistedElliptic.TorusResolution` as in `TamagawaTriangle`.
The index `R.d` is the order of the cokernel on degree-one adelic
classes. The calculation uses the following two additive groups
constructed from the character complexes in `TamagawaDuality`.

* `ambientX R` consists of invariant geometric characters of \(T\)
  trivial on \(T_{\rm sc}\). These represent \(X^*(G)^\Gamma\).
* `stableX R` is the group of invariants in \(X^*(T)/v^*X^*(V)\).
  It represents \(X^*(S^\theta)^\Gamma\), including torsion.

`fullRestriction` is passage to the quotient. Write \(I_0\) for the
index of its image. The first conclusion is \(d I_0=n\), the formula
on p. 913, where \(n\) is the order of `Components ρ`. As in
`TamagawaComponents`, the module with action \(\rho\) is to present
the dual kernel \(Z(\hat G)/(Z(\hat G)\cap\hat T^{\hat\theta,0})\).
Its fixed dual is identified by an exponential presentation. The
statement assumes finite component group, the invariant lifting and
period hypotheses of that presentation, the vanishing, continuity
and adjoint pairings of `TamagawaDuality`, a discrete action on the
first character complex and injectivity of the pullback by \(v\).

## The twist and measures

The twist on `ambientX R` is supplied as an automorphism. On the real
dual its action is precomposition with the inverse. `splitDet` is the
absolute determinant \(\delta\) of \(1-\theta\) on the quotient by its
kernel. The topological group \(Z\) represents
\(Z(\hat G)^{\Gamma,0}\cap\hat T^{\hat\theta,0}\). Write \(k\) for
its finite component order. The relative index of the image of
`thetaRestriction` in the full image is assumed to be \(\delta/k\),
the Kottwitz–Shelstad calculation cited at the top of p. 914.

Use (8) of p. 914 to interpret `stableX R` as the invariant characters
of \(I^\star\). The map \(r\) represents restriction to the invariant
characters \(B\) of \(\bar G^\star\). Its kernel and cokernel are
finite and \(x=|\ker r|/|\mathrm{coker}\,r|\). The composite with
`thetaRestriction` is injective and the two outer free groups have
bases of the same size. Their integral duals are identified with
lattices `LG`, `LH` in a common measured real vector space, with the
dual composite inducing inclusion. Write \(v_G,v_H\) for the two
covolumes and \(J\) for the index of the twisted restriction image in
`stableX R`. With a nonzero Tamagawa number \(\tau=\tau(G)\), set
\[
 C=\delta^{-1}\tau v_G^{-1}n^{-1}k .
\]
The remaining conclusions are (7) and the lemma of VII.7.14,
\[
 x v_H=Jv_G,\qquad d=x^{-1}\tau C^{-1}v_H^{-1}.
\]
The geometric identifications of the character groups, the second
intersection, the duality inputs and the cited relative-index formula
are external to this calculation.
