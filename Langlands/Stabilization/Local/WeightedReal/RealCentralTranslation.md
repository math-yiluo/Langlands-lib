# Central translation on the real invariant quotient and orbital distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.2.1, pp. 496–497, introduce central translation on
geometric distributions and use the orbital case of (7) before the
induction involving endoscopic transfer. `RealCentralTranslationStatement`
states this orbital case in a rational twisted chart. It does not address
the transfer step of (7).

Use a real affine group scheme of finite type with a finite-dimensional
Lie group chart, a twist $\alpha$, source data $D$ and the convergence
statement `Transfer.Archimedean.OrbitalStatement`. Write $A$ for
`realArchOrbital V D h`. For $z\in Z_G(\mathbb R)$, the pullback
$P_z f(x)=f(zx)$ induces a unique continuous complex linear automorphism
$T$ of $A.Q$ satisfying the assertions below. The formula on projected
tests determines $T$.

* At a regular point $p$, the full stabilizers of $p$ and $zp$ agree.
  For $q\in A.Q$ the regular coordinate at $p$ of $Tq$ is
  $c(dh_p,dh_{zp})^{-1}$ times the coordinate at $zp$ of $q$. Here
  $c$ is `haarScalarFactor` with $dh_p=c(dh_p,dh_{zp})\,dh_{zp}$.
  `moveOrbitMeasure` transports measures along subgroup equality.
  The reciprocal appears because the ambient measure is fixed and the
  quotient measure scales inversely with the stabilizer measure.
* The transpose $\delta\mapsto\delta\circ T$ carries distributions
  supported on $S$ to distributions supported on $zS$ and preserves
  `realGeom` in both directions. This is the finite union of orbits
  support condition of I.5.2, pp. 120–122, as used in V.1.3, p. 474.
* Given models of the algebraic centralizers at all points, take the
  real points $N(p)$ of their identity components, with the inclusion
  in the stabilizer and the indicated integrability for orbital forms.
  Then $N(p)=N(zp)$. Each orbital form composed with $P_z$ is the orbital
  form at $zp$ using the same ambient Haar measure and the transported
  orbit measure. This includes singular points. A continuous form on
  $A.Q$ pulls back to the complex span of these orbital forms exactly
  when its transpose does.

The use of arbitrary support sets and independently chosen Haar measures
makes explicit the effect of translation before any choice of compatible
normalizations at different points.
