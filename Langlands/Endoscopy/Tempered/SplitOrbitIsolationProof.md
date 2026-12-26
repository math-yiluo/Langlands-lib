# One isolating test for all other nilpotent orbits

`Langlands.Endoscopy.SplitBC.splitOrbitIsolation` proves
`SplitOrbitIsolationStatement`. After installing the topology and the
local field structure of $F$, together with local compactness, total
disconnectedness and continuity of the adjoint action on the Lie algebra
$X$, the proof assembles four results.

1. `splitOrbitConvergence` supplies absolute convergence of the orbital
   integral of $Y$ on all Schwartz–Bruhat tests and a distribution $D$
   with $D(f)=\int f(g^{-1}\cdot Y)\,d\nu$ for the given compatible
   quotient measure $\nu$.
2. `Tempered.orbitSupport`, applied to this convergence and to $D$, gives
   finiteness of the image of $\nu$ on compact sets, invariance of $D$
   under the adjoint action, the support formula
   $\operatorname{supp} D=\overline{G\cdot Y}$, and in every neighborhood
   of a point of the orbit a test of orbital integral one.
3. `splitOrbitScaling` supplies the exponent $2n^2$ for square dilation.
4. `splitCentralizer` shows that $Y^k=0$ exactly when $k$ is at least the
   matrix size `size b n`, i.e. $Y$ has maximal nilpotence index. Thus
   `splitOrbitOpen` gives a map $a$ into the group with $a(Y)=1$,
   continuous at $Y$, and a neighborhood of $Y$ on which every nilpotent
   $X$ satisfies $a(X)\cdot Y=X$; there **every** nilpotent belongs to the
   orbit of $Y$.

Given a neighborhood $U$ of $Y$, intersect it with this neighborhood and
take from step 2 a test $f$ with $D(f)=1$ supported in the intersection.
Every nilpotent in the support of $f$ then lies in the orbit of $Y$.

Let $E$ satisfy `OtherNilpotent Y`: it is the orbital integral of a
nilpotent $Z$, with some quotient measure, such that $Y$ is not in the
orbit of $Z$. For every group element $g$ the conjugate $g^{-1}\cdot Z$ is
nilpotent, by transport of nilpotency along the conjugation algebra
equivalence. If $f(g^{-1}\cdot Z)\neq 0$, then $g^{-1}\cdot Z=a\cdot Y$
for some $a$, so $Y=(a^{-1}g^{-1})\cdot Z$ lies in the orbit of $Z$, a
contradiction. Hence the integrand $q\mapsto f(g^{-1}\cdot Z)$ vanishes
identically and $E(f)=0$, independently of the quotient measure used for
$E$. This private step is `vanishes_off_principal`.

The public lemma `OtherRegular.otherNilpotent` shows that every
distribution satisfying `OtherRegular Y μ E` also satisfies
`OtherNilpotent Y E`. The second representative $Z$ has the form
`∑ i, c i • negativeSimple b F i` with all `c i ≠ 0`, so `splitCentralizer`
gives $Z^{N}=0$ for the matrix size $N=$ `size b n`; the same orbit
condition, quotient measure and orbital integral formula are kept. Such distributions are
therefore among those killed by the isolating test.
