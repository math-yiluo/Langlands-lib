# Isolating one central translate at a finite place

Arthur, *A stable trace formula III. Proof of the main theorems*, §2,
pp. 15–16 and §9, pp. 129–131, sums over the image of the rational
centre bounded outside $S$ modulo the central torus at $S$. In (9.3)
and (9.4) the coefficient comparison needs a way to isolate individual
terms even if this image is infinite. `UnipotentLocalizationStatement`
states a simultaneous projection property for the two bases at $V=S$.

## Local sets and tests

Fix a global $K$-group $G$, its centre `Q`, central data $(Z,\zeta)$,
a finite set of places $S$ and a finite place $v\in S$.
`GlobalKGroup.taggedPoint` retains both the local component and the
point in it. `GlobalCentralTorus.StableClopen` describes subsets of
this disjoint union which are clopen on each component and have the
same membership for points geometrically conjugate after multiplication
by a local torus point. The comparison uses the frame even across
distinct components.

Let `T` be a space of geometric tests at $S$ with support compact modulo
$Z_S$, closed under the rational central translations bounded outside
$S$. Assume `T.StableCutoffs` at $v$, meaning that restriction by the
indicator of any such local set preserves the space. The conclusion
includes closure under the Weyl cutoffs of `AdmissibleUnipotentIndependence`.

`D.StableOrbitalKernels` says that the stably null tests for a distribution
basis `D` form the common kernel of linear forms each supported on a set
whose local points at $v$ are pairwise geometrically conjugate modulo the
torus. This hypothesis is used for the unstable case. It implies the
single Weyl fibre kernel property since the adjoint polynomial is constant
on each such set. The support criterion is vanishing on tests whose
topological support misses the set, as in the conventions of Arthur,
*A stable trace formula I. General expansions*, §1, pp. 15–17.

## Projection property

Write $\tau_y$ for `Q.classTranslate` for a class $y$ in
`Q.BoundedQuotient Z S`, using its chosen representative. Write $L$
for any invariant evaluation in `D.Γunip` or extended endoscopic
evaluation in `D.ΔEunip`. Given a test $f$, there is a finite set $s$
of classes such that
\[
  L(\tau_y g)=0\qquad(y\notin s,\quad
  \operatorname{supp}g\subseteq\operatorname{supp}f).
\]
The set works for all the indicated evaluations and all such $g$.
For any class $z$, there is a stable clopen set at $v$ whose indicator
cuts $f$ down to a test $g$ satisfying
\[
 L(\tau_y g)=\mathbf 1_{y=z}L(\tau_y f)
\]
for every $y$ and every $L$ above. The support of $g$ is contained in
that of $f$, hence admissible support is preserved. Under
`D.StableOrbitalKernels` the cutoff also preserves stable nullity.

## Geometric argument behind the statement

The identity semisimple class modulo the torus stays an identity class
under geometric conjugacy across components, by compatibility of the
central torus with the frame. The invariant vectors in such a part are
supported over the unipotent set modulo $Z_S$. The extended basis
vectors there are finite combinations of those invariant vectors.
`TranslateFinitenessStatement` gives a finite set of possible images on
each component on the given compact bound. Agreement modulo the torus in
one component at one place for rational central points implies agreement
in the quotient. Indeed the frame transports membership in the torus,
and membership of a rational point in a closed subgroup can be checked
after extension of the ground field. There are finitely many components.

It therefore suffices to separate pairs at $v$. Over an algebraic closure
one can use a faithful representation of a component modulo the torus.
The distinct central images are commuting semisimple matrices. On a
common eigenspace where they differ, the trace distinguishes them and
is unchanged on multiplying by a unipotent element. This is the trace
argument of `CentralClassSeparation`, with the extra requirement of
compatibility across components. The eigenspace is invariant since both
matrices are central. Transporting its character by the frame gives a
regular function on each geometric component with the same values on
geometrically conjugate points. The finitely many coefficients involved
lie in a finite extension. A ground-field linear coordinate distinguishing
the two values gives a continuous function on rational points, since each
coordinate is a regular function there. Clopen neighbourhoods in the
finite completion separate its values. Intersect the finitely many cuts
for $z$ against $s\setminus\{z\}$. Clopenness keeps the support of the
difference away from the selected orbits and the support of the cut test
away from the other orbits. This works for derivatives as well as orbital
integrals. The same argument on each support defining stable nullity
explains the unstable assertion.

The module states the projection property under the indicated test space
hypotheses. It does not assert that the quotient itself is finite.
