# Central averaging of the compact point integral

This is a consequence of the central transport procedure in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.2.2, pp. 957–958, applied to the ordinary compact
integral of VIII.1.9(1)–(2), pp. 954–955. It concerns the upper
ordinary term used in the auxiliary form of VIII.2.5, pp. 960–961.
Stability of the subtraction is a separate issue.

`CentralTower` uses the auxiliary central extensions of a bottom
space \(Y\) and the ambient levels \(V_g\), with `TargetLevi`
inclusions, matching characters and compatible source measures.
The upper source charts have trivial twisting character. The group
\(Z\) is identified topologically and algebraically with the rational
points of the auxiliary central torus of \(Y\). Write \(i(z)\) for
its image in the upper Levi, \(i_g(z)\) for the image in the ambient
group, and \(\chi\) for the transported auxiliary character.

Use the [measured compact point row](TwistedRecursion.md) on the
upper groups. Write \(T_g(f,p)={}^cI_M^g(p,[f])\). In addition to
`PointLaws`, `CentralTower.Laws` requires the following inputs.

* The kernel on \(Z\) of the linear part of the ambient height is
  compact. This is the central height condition used in VIII.2.2.
* Translation \(\tau_z f(x)=f(i_g(z)^{-1}x)\) acts on the uncorrected
  measured value by \(p\mapsto i(z^{-1})p\), and the compact maps
  commute with translation on representatives. These are the central
  equivariance inputs from local weighted orbital integrals and the
  compact map formalism of VIII.1.4 and VIII.1.6.
* With a fixed Haar measure \(dz\), the usual auxiliary test projection
  of the local transfer theory is given by
  \(P_g f(x)=\int_Z f(i_g(z)x)\chi(z)\,dz\). It is surjective and its
  kernel is contained in the span of the images of
  \(\tau_z-\chi(z)\operatorname{id}\). The target is the actual space
  of locally constant tests transforming by the inverse character and
  supported over a compact set downstairs.

`TwistedCentralStatement` asserts compact support in the central
variable and integrability of the character-weighted integrand. There
is a unique linear map on the auxiliary tests satisfying
\[
 I_g(P_g f)(p)=\int_Z T_g(f,i(z)p)\chi(z)\,dz,
 \qquad I_g(u)(i(z)p)=\chi(z)^{-1}I_g(u)(p)
\]
and the following support condition. For each \(u\), a single compact
set in the bottom chart downstairs suffices. The value vanishes when
the projection of \(p\) lies outside its twisted conjugates. In
particular the lift of the test entering the integral may be chosen
freely with the stated projection.
