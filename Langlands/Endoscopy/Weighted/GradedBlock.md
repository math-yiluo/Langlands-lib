# Projection of radical Haar measure and commutators to a graded block

`RankOne.GradedBlockStatement` constructs the base coordinate used in
[WallRepresentative](WallRepresentative.md). This is a derived local
lemma for Arthur, *The local behaviour of weighted orbital integrals*,
§3, (3.2)–(3.4), pp. 237–238, and Lemma 3.1, pp. 239–240. The application
uses the central parameter of the modified weights in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195.

Let $U$ be a second countable topological group equipped with a
sigma-finite left Haar measure $du$, and $F$ a nonarchimedean local
field. Use Borel structures throughout. A `GradedBlock` gives a continuous
homomorphism $q:U\to H$ restricting to the identity on the subgroup $H$,
and a homeomorphism $E:F^n\to H$. This homeomorphism takes negation to
inversion and the multiplication $p$ of [GradedLaw](GradedLaw.md) to the
group multiplication. Write $π=E^{-1}q$. The intended $H$ is the radical
in the rank-one Levi across a wall. Existence of this retract and chart
is a geometric hypothesis.

* For each additive Haar measure $ν$ on $F$, $π_*du$ is absolutely
  continuous with respect to $ν^{\otimes n}$. To see this, let $Z$ be
  a Borel null set in $F^n$. For fixed $u$, the map
  $x\mapsto π(E(x)u)=p(x,π(u))$ preserves additive Haar measure by the
  filtration congruence and `UnipotentBijectionStatement` with identity
  linear part. Fubini gives a translate $E(x)$ for which almost every
  $u$ avoids $Z$ under this map. Left invariance then gives
  $du(π^{-1}Z)=0$. No normalization of Haar measure on the kernel is
  needed.
* Suppose $a$ is a continuous automorphism of $U$ with continuous inverse,
  taking $\ker q$ into itself and satisfying $q(a(E(x)))=E(D_zLx)$.
  Here $D_z$ is dilation by the positive weights and $L$ is the fixed
  linear operator in the graded law. Then
  $π(a(u^{-1})u)=Δ_{z-1}(π(u))$. Indeed $uE(π(u))^{-1}$ lies in the
  kernel, so the projected inverse and product have coordinates
  $-D_zLπ(u)$ and $p(-D_zLπ(u),π(u))$, respectively.
* For a representation $ρ$ of $U$ on a finite coordinate space and a
  nonzero vector $v$ fixed by $\ker q$, suppose the vector polynomial
  $f$ satisfies $f(x)=ρ(E(x)^{-1})v$. The same decomposition gives
  $f(π(u))=ρ(u^{-1})v$. Also $f(0)=v$ since $E(0)$ is idempotent, so
  at least one coordinate has nonzero constant term.
