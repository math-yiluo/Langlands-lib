# Central averaging of the ordinary epsilon map

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–57, reduces decay of a unitary trace to decay against matching
tempered forms and writes the local epsilon class as a compact term
plus the ordinary theta term minus the endoscopic one. The construction
below combines the averaging operation of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.2,
pp. 957–958, after (1), with the realization problem in VIII.4.4 (1),
p. 975, and the compact comparison in (5), p. 977. The display after
(5) prints the theta terms in the opposite order to Arthur. Here the
comparison map $\theta$ is a parameter of
[`Realizes`](../../Local/EpsilonMap.md). The convention for the
regular defect is always $I^E-I$.

Let $O$ have lattice of heights $L$, let $Z$ be closed and central
with compact height fibres, and use the orbital translation law for
$Z$. Fix its smooth unitary character $\omega$ and Haar measure $dz$.
On ordinary compact inputs $f$ satisfying the exceptional germ
conditions, assume an ordinary realization
$$
  \epsilon f = \theta f + O.\mathrm{ofCompact}(c f)
$$
with $c$ linear. Suppose each $\theta f$ is in
[`periodizableClasses`](PeriodizedCorrection.md). This requires a
representative compact on each coset of central heights and rapid
height coefficients against the specified matching forms.
`compact_mem_periodizableClasses` uses the compact test itself on
every coset and the compact height estimate. Thus $\epsilon f$ is
periodizable too.

`periodizedEpsilon` applies [orbital averaging](OrbitalPeriodization.md)
to $\epsilon f$. Wherever $Z i$ lies in the chosen regular locus $V$,
`eval_periodizedEpsilon` proves integrability and gives its value
$$
  \int_Z \omega(z)\,(I^E-I)(\operatorname{ev}_{zi})(f)\,dz .
$$
The resulting class transforms by $\omega^{-1}$. If $V$ is stable
under the action, `eq_periodizedEpsilon` identifies any central class
having these values on $V$ with this average. Indeed their difference
in the ordinary almost compact quotient has zero values on $V$.
Uniqueness in `Realizes` at the zero test forces it to vanish.

For a set of indices meeting every central orbit,
`orbitalPeriodization_ofCompact` identifies the average on compact
classes with [central projection](CentralOrbitalProjection.md) followed
by inclusion. Both operations integrate the same values with the same
$dz$. Hence `periodizedEpsilon_compact` expresses the average as the
average of $\theta f$ plus the central projection of $c f$.

In finite real dimension with discrete $L$, choose one height above
each element of $L/H(Z)$. `rapid_periodizedEpsilon` gives rapid decay
there against matching forms. For an irreducible admissible
unitarizable representation with the given central character,
`rapid_of_averaged_defect` assumes cuspidality of the central class,
the averaged values on $V$, a locally constant height on class
parameters, the central power hypothesis, and membership of the
character distribution in the span of
[`virtualFamily`](UnitaryHeights.md). It applies
[`rapid_central_unitary`](CentralDecay.md) with correction equal to
the negative average of $\theta f$. The sum with the central class
is compact modulo $Z$ by the preceding formula. The result is rapid
decay of the character on the chosen slices of the given representative.
