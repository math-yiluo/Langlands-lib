# Spectral descent for the twisted trace image

These are internal sufficient conditions for a proof by induction on dimension
of `UniformTraceImageStatement`. The realization problem comes from
J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§6.1, p. 128, including the complement on the level. The organization by
levels, proper induction and a residual discrete part is motivated by
G. Henniart and B. Lemaire, *La transformée de Fourier pour les espaces
tordus sur un groupe réductif p-adique. I. Le théorème de Paley-Wiener*,
arXiv:1309.2500v1, §§3.1–3.3 and 4.7–4.9. The precise subspaces and
identities below are formulated here for the rational charts and the
tempered tests of `UniformTraceImage`. They are auxiliary propositions.

Throughout, $M$ is a source over a nonarchimedean local field of characteristic
zero with `AdmissibleCharacter M`. In its left coordinates `Tests M` consists of
Schwartz–Bruhat functions, `Dist M` is the space of distributions and `Level M`
consists of compact open subgroups. `Good M a` requires polynomiality of the
linear form $a$ on exactly the families of `OnInductions`. `tempered M` is the
span of the traces of all `TemperedOmega M`. `blind M H` spans traces of those
with zero $H$-fixed space. `visible M K` uses only representations whose
ordinary representation is irreducible with nonzero $K$-fixed space.

## Uniform compression

`CornerStatement` assigns two levels $K,U$ to each $H$. Given any test $f$,
there must be a $U$-biinvariant test $g$ such that for each tempered trace
$t$ there exists $x$ in `visible M K` with $t-x$ in `blind M H` and
$t(g)=x(f)$. This is the form of compression suggested by projecting to
the Bernstein components meeting $H$ and representing traces in a common
Hecke corner. If $a$ vanishes on `blind M H`, matching it on `visible M K`
therefore suffices. The intermediate $f$ can have arbitrary level.

## The dimension filtration

`below M n` spans all values of the inducing families in `OnInductions` for
which the inducing group has Lie dimension strictly less than $n$. The step
at the dimension of $M$ is called `proper M`. `Kills f V` means every member
of $V$ vanishes on $f$. For a chart $Q$ from $N$ to $M$, `IsInduction Q I`
specifies the linear map $I$ on the traces of the imaginary twists of ordinary
irreducible tempered data. Its prescribed value is `inducingTrace` with the
operator at the ambient origin. It uses all full lattice coordinates in
universe zero and all common pictures satisfying `SameRestriction` and
`Induces`.

* `GradedJacquetStatement` asks, for each $n < \dim M$, for finitely many
  admissible inducing groups $N_i$ of dimension $n$ with charts, induction
  maps $I_i$ and linear lifts $L_i$ of tests. For $x$ in `below M (n+1)`
  there must be $y_i$ in `tempered` of $N_i$ with
  $$x-\sum_i I_i y_i\in\mathrm{below}(M,n),\qquad
    x(L_i g)=y_i(g)\quad\text{if }g\text{ kills the proper layer of }N_i.$$
  This is designed for a geometric lemma argument in which smaller
  intersections drop out on cuspidal tests and the leading multiplicities
  are absorbed into the lifts. In particular the same $y_i$ must satisfy
  both requirements. No surjectivity of the trace transform is stipulated.
* `InductionRestrictionStatement` concerns each such chart and any map
  satisfying `IsInduction` with $\dim N < \dim M$. The map takes `proper N`
  into `below M` at $\dim N$, takes `blind N K` into `blind M H` for some
  $K$ depending on $H$, and pulls `Good` forms back to `Good` forms.
  These are the compatibilities needed from induction in stages and the
  compact picture. In particular they let one restrict a residual form
  vanishing on the preceding layer and seek a realizing test on $N$ that
  kills `proper N`.
* `IdentityInductionStatement` requires polynomiality of a `Good` form on
  every imaginary twist family of an ordinary irreducible tempered datum of
  $M$ in full lattice coordinates. This is the expected consequence of using
  the whole parabolic.

## The remaining quotient

Fix full lattice coordinates $e$ for the height, with image $\Gamma$.
`multiply e b` multiplies a test by an arbitrary complex function $b$ of
this height.

`CuspidalSeparationStatement` asks for a subspace $W$ of tests killing
`proper M`, stable under these multipliers and all left translations by the
center. Any member of `traceSpan M e` vanishing on $W$ must belong to
`proper M`. Here `traceSpan` includes all imaginary twists. This is the
separation direction needed for applying a linear form on the quotient.

`EllipticFinitenessStatement` asks for finitely many tempered data $\tau_i$
with irreducible underlying representation whose imaginary twists span
`visible M K` modulo `proper M`, in the sense of containment in the sum.
It also asks for a finite linear combination $p$ of characters of $\Gamma$
with $p(0)=1$. Every height where $p$ is nonzero must be the height of a
central element whose left translation preserves all the chosen traces.
The normalization is motivated by adjusting each representative by an
imaginary twist on a common lattice of central translations. For example,
for a finite-index lattice of common periods one can average the characters
of the finite quotient. The weight permits isolating heights related by
such translations while staying in the linear span of imaginary twists.
