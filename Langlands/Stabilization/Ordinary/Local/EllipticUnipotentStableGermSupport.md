# Stable values of the top germ modulo induction

In the central case of (3.5), Arthur, *A stable trace formula III*,
§3, pp. 35–36, restricts the elliptic unipotent indices using results
on cuspidal functions. We isolate the case $M'=M^*$. The regular
elliptic hypothesis below is modelled on the stability in Arthur,
*On the transfer of distributions. Weighted orbital integrals*,
§10, Proposition 10.3(b), pp. 102–104. We use cuspidal tests to study
the **coefficients** of the germ. Arthur's cancellation of parabolic
**evaluations** on p. 36 uses $\mathcal H^0$ as defined on pp. 27–28.

Let $M$ be a proper source Levi of $X$ over a nonarchimedean local
field of characteristic zero. Fix a triplet, stable inputs $S$, a
system $B$, row laws, and germ centres $D$ on $M$ and $U$ on $X$.
Write $E$ for `S.integral B`, $s(p)$ for the stable orbital row on
$M$, and $N$ for the intersection of `X.elliptic` with the kernel of
the ambient stable rows. `EllipticUnipotentStableGermSupportStatement`
assumes the following inputs.

* There are Levi covers of $M$ and $X$, the latter finite, with
  `StableRegularDescent` for the ambient-regular images in the
  cover of $M$.
* Local induction holds for stability and stable germs in the
  specified domains. For $f\in N$, $E(s(p))(f)=0$ for $p$ elliptic
  in $M$ and regular in $X$.
* The equisingular expansion `S.Equisingular B` holds. The stable
  distributions over the fibre of $D$ lie in the span of
  `cuspidalStabilityGenerators` there.
* On the filter at $D$ of stable equisingular inputs there is an
  expansion with linear top germ $g$ taking values in the fibre of
  $U$. For each test, eventually
  \[
    E(\delta)=g(\delta)+E(D.\mathrm{ordinary}(\delta))+J(\delta)
  \]
  on that test, where $J$ is the given finite sum of intermediate
  `StableGermTerm` contributions.

Let $W$ be the sum of `parabolicFibre` for the cover of $X$ at $U$
and the stable distributions over that fibre. Then $g(s(p))$ lies
in $W$ for all sufficiently near ambient-regular points at $D$.
For the second conclusion assume that all sufficiently near
equisingular values at $D$ have fibres which are stable equisingular
classes and admit rational orbit representatives. Then $g(\delta)$
lies in $W$ eventually on the stable equisingular filter itself.

Both assertions include coordinate vanishing. In any basis of the
fibre at $U$, if a subset of indices spans a subspace containing the
part in $W$, all coordinates outside that subset vanish. For a
central translate of the unipotent fibre the intended subset consists
of parabolic and stable indices. Realization of the geometric inputs
and of such an adapted basis is separate. The case $M'\ne M^*$ is
outside this statement.
