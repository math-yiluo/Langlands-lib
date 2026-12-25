# Proof of the comparison of raw orbital integrals

`Langlands.Endoscopy.Transfer.orbitalComparison` proves
[`OrbitalStatement`](Orbital.md). The statement has three clauses, and the
proof treats them in order.

## The trace formula integrals

For the trivial character every element of the full stabilizer $I_p$ lies in
the kernel, so `weightedOrbit` takes its descending branch. The private lemma
`trace_eq` unfolds `twistedOrbitalIntegral`, `orbital` and
`Langlands.TraceFormula.twistedOrbitalIntegral`. It compares the two
integrands pointwise on $I_p\backslash A$ by quotient induction: at the coset of
$x$ both equal $f(x^{-1}p\theta(x))$, the first with the factor $1$. Both
sides integrate against the same quotient measure `m.ν`. This argument works
for every automorphism $\theta$ and every function $f$, and does not use the
Haar hypothesis on the ambient measure. The identity automorphism
`MulEquiv.refl A` gives the comparison of `orbitalIntegral` with
`Langlands.TraceFormula.orbitalIntegral`.

## The source

Convergence on the neutral quotient $U\backslash G(F)$ is
`Langlands.Endoscopy.SimultaneousTransfer.Source.convergence`. It applies
the weighted integrability theorem `weightedIntegrable` to the properness of
the semisimple orbit map given by `semisimpleOrbitProper`.

For convergence on the full quotient $I\backslash G(F)$ the proof shows that
the orbit map $Ix\mapsto x^{-1}p\theta(x)$ is proper (the private lemma
`full_proper`) and applies `weightedIntegrable` to the full stabilizer.
Properness comes from `TwistedSpace.isProperMap_cosetOrbit_of_isClosed`,
which needs two inputs:

- The rational twisted class of $p$ is closed.
  `isClosed_range_conj_of_geometricClass` derives this from closedness of
  the geometric class and openness of the rational classes inside it. The
  geometric class is closed by `geometricClassClosed_of_twistedClassZariskiClosed`
  applied to `twistedClassZariskiClosed`, at the semisimple point given by
  the regular model of $p$. The openness comes from `rationalClassOpen`.
- The quotient of $I$ by itself is finite. The private lemma `self_finite`
  shows that it is a single point: every coset contains the identity.

The component identity and the vanishing come from `centralizerIndex` with
the subgroup $U\le I$ of `Source.le`. Its commutation hypothesis, that each
element of $I$ commutes with each element of $U$, is an instance of
`RegularModel.commute`: any two elements of $I$ commute, because the regular
model of the centralizer is commutative. `Source.components` supplies the
`Components` witness relating the two measures. For the
continuous character $\omega$ and the continuous Schwartz–Bruhat test $f$,
the theorem gives

$$
d_p^{-1}\int_{U\backslash G(F)}\omega(x)f(x^{-1}p\theta(x))\,d\dot x
  = O_p^{\theta,\omega}(f),
$$

which is the identity with `sourceOrbital`, and the vanishing of the neutral
integral when $\omega$ is nontrivial on $I$.

## The auxiliary side

`stableConvergence`, applied to `semisimpleOrbitProper` and
`orbitIntegrable`, gives `Stable.Converges`, the convergence of every
auxiliary orbital integral.

For the covariance, suppose $q$ is geometrically conjugate to $cp$, and let
$R$ and $T$ be transversals for $p$ and $q$. After the factor
$\chi(c)^{-1}$ is moved inside the sum over $R$,
`StableRepresentatives.sum_translate` reduces the identity to pairs
$t\in T$, $r\in R$ with $t=c\cdot x^{-1}r\varphi(x)$ for some
$x\in J(F)$. For such a pair:

- The action by lifts of the projection $\bar x$ of $x$ is twisted
  conjugation by $x$ (`lifted`). So $t=c\cdot\bar x\cdot r$ for the action
  of $H(F)$.
- The projection kills the central image of $c$ (`kernel`), and carries the
  action to twisted conjugation downstairs (`projects`). So the projected
  square-root discriminants of $t$ and $r$ agree by `sqrtDiscriminant_conj`.
- `Stable.normalized_translate`, which uses `Stable.Coherent`, gives
  $\sqrt{|D(\bar t)|}\,O_t(f)=\chi(c)^{-1}\sqrt{|D(\bar r)|}\,O_r(f)$ for the
  discriminant-normalized forms.

The common square-root discriminant is nonzero by
`Auxiliary.discriminant_ne_zero` and cancels, leaving
$O_t(f)=\chi(c)^{-1}O_r(f)$. Summing over the transversals gives
$SO_q(f)=\chi(c)^{-1}SO_p(f)$.
