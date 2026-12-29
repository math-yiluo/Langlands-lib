# Simultaneous target representatives for ordinary exponential transfer

Let $\pi:J\to H$ be an ordinary auxiliary extension with the stable orbital
data `S` over a characteristic-zero nonarchimedean local field. Both twists
are the identity. `Langlands.Endoscopy.Transfer.Exponential.TargetClassesStatement`
assumes `Tempered.GeometricChartStatement`, `Tempered.SmallStableStatement`
and `Tempered.StableDiscriminantStatement`.

There exist an invariant exponential chart $M$ on $H$, a lift $B$ for `S`
and a neighborhood $V$ of the identity in $J(F)$ contained in the lift.
For every regular $p\in V$ there is a Lie coordinate $y$ in the chart with
$M(y)=\pi(p)$. Suppose every rational point in the geometric Lie class of
$y$ is regular in the sense of `LieKernel.Regular`. Then for **every** norm
datum for which $\pi(p)$ is strong, there exist `TargetClasses S M B p y`.
The neighborhood and Lie coordinate are chosen before the norm datum.

`TargetClasses` gives the following data for the target side of `Exponential.Row`.

* A transversal of rational adjoint orbits in the geometric Lie class of
  $y$ is indexed bijectively by the given stable representatives upstairs.
* Each Lie representative belongs to the chart, is regular and exponentiates
  to the projection of its partner. The partner belongs to the lift.
* The neutral centralizer points used by the projection model exhaust the
  full rational centralizer downstairs. The Lie discriminant factors of all
  representatives equal the nonzero factor at $y$.

The construction uses the invariant chart and auxiliary lift, the uniform
coverage of regular classes in `StableChartStatement`, and projection of
stable transversals in `AuxiliaryClassesStatement`. It supplies the geometric
data for comparing target sums. Equality of the chosen quotient measures,
identification of the endoscopic Lie rows and comparison of transfer factors
are separate conditions.
