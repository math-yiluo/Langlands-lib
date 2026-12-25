# Proof of the two quotient bounds for moving twisted units

`Langlands.Endoscopy.Weighted.Unramified.movingUnitStatement` proves
[`MovingUnitStatement`](MovingUnit.md), the criterion for the families
`unitTerms` of [`UnitDeformation`](UnitDeformation.md) in the deformation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. It is the conjunction of `projectedInvariance`, proving
`ProjectedInvarianceStatement`, and `movingUnitTerm`, proving
`MovingUnitTermStatement`. The proof follows the outline on the page of the
statement. Its inputs are:

- `twistedWeight_eq_projectedWeight_of_heightsUnder` in
  [`CentralizerWeight`](CentralizerWeight.md) and `weightHull`, the proof of
  `WeightHullStatement` in [`WeightHullProof`](WeightHullProof.md);
- `arthurWeight_add_const` in [`LieClassChangeProof`](LieClassChangeProof.md),
  `twistedWeight_congr` in [`CentralizerHeight`](CentralizerHeight.md) and
  `GMFamily.mem_leviSpaces_iff`;
- `parabolicIncidenceStatement`, the proof of `ParabolicIncidenceStatement` in
  [`ParabolicIncidenceProof`](ParabolicIncidenceProof.md), of which only the
  third component `UnitIncidenceStatement` is used;
- `shiftedUnitIntegrability`, `twistedUnit_test_conj` and
  `continuous_of_rightInvariant_openSubgroup` in
  [`UnitIntegrabilityProof`](UnitIntegrabilityProof.md).

## Projected weights

Let $\Phi$ be a root set, $a$ a Levi space and $L$ an element of
`leviSpaces Φ a`. By `mem_leviSpaces_iff`, $L\subseteq a$ and $L$ is itself a
Levi space for $\Phi$. Let $H,H'$ be full height families on $a$ and $T,T'$
families on $L$ lying under them (`HeightsUnder`), with all four negatives
positive orthogonal, and suppose $H'_Q=d+H_Q$ for every chamber $Q$ of $a$.

Write $V$ for `relativeSpace Φ L` and $\mathrm{pr}_V$ for the orthogonal
projection onto $V$. `twistedWeight_eq_projectedWeight_of_heightsUnder`,
applied with `weightHull`, gives
$$
  \texttt{twistedWeight}\ \Phi\ L\ T
  =\mathrm{vol}_V\,\mathrm{conv}\{\mathrm{pr}_V(-H_Q) : Q\},
$$
and the same for $T'$ and $H'$. Since $\mathrm{pr}_V$ is linear,
$\mathrm{pr}_V(-H'_Q)=\mathrm{pr}_V(-d)+\mathrm{pr}_V(-H_Q)$ for every chamber
$Q$. The second hull is the first one translated by $\mathrm{pr}_V(-d)$, and
`arthurWeight_add_const` says that this translation does not change the
volume. The Lean proof unfolds `projectedWeight` to `arthurWeight` with the
Borel structure on $E$ and rewrites the family of projected points in this
form.

## The moving units

In `movingUnitTerm`, write $\mathcal H(g)$ for the full heights `D.H g` and
$T_J(g)$ for the projected heights `D.T J g` at an intermediate Levi space
$J$. The height hypothesis supplies $d:M\to a$ with $d(1)=0$ and
$\mathcal H(j(l)gk)_Q=d(l)+\mathcal H(g)_Q$ for $k$ in the level $K$ of the
twisted unit and every chamber $Q$ of $a$.

**Invariance of the intermediate weights.** For $l'$ in the subgroup $L$ of
$G$ put $l=j^{-1}(l')$, so that $j(l)=l'$. The families $\mathcal H(g)$ and
$\mathcal H(l'gk)$ differ on the chambers by the common vector $d(l)$. The
positivity of their negatives is `D.positive`, and `D.projects` gives the
positivity and `HeightsUnder` for $T_J(g)$ and $T_J(l'gk)$. Projected
invariance yields
$$
  \texttt{twistedWeight}\ \Phi\ J\ T_J(l'gk)=\texttt{twistedWeight}\ \Phi\ J\ T_J(g)
$$
for all $l'\in L$, $g\in G$ and $k\in K$.

**Eventual integrability.** Fix a shift $h$ in the neighbourhood where
$p(h)=\iota(b(h)\cdot p)$ and the radical is isolated over the class
$\pi(b(h)\cdot p)$. `UnitIncidenceStatement`, applied with the subgroup $L$,
the multiplicative equivalence underlying $j$, the contracting element $a$, the
point $y=b(h)\cdot p$ and the decomposition $G=LNK$, gives a compact set in
$L\backslash G$ containing $Lg$ whenever the test does not vanish at
$g^{-1}p(h)g$. This is the per-shift hypothesis of
`ShiftedUnitIntegrabilityStatement`. With the Levi twisted space $V$, the base
point $p$, the central shifts $b(h)$, the unshifted Levi integrability
hypothesis and the invariance above, `shiftedUnitIntegrability` gives
`D.IntegrableAt h` for all generic $h$ near $1$.

**Outer descent.** `MovingOrbit.Outer` for the system `W` over the semisimple
centralizer $H$ is witnessed by the level $K$ as an open subgroup, compact by
`U.isCompact`, and the compact set $T\subset H\backslash G$ of the hypothesis.
The eventual expansions over $T$ are the last hypothesis. It remains to check,
for $h$ in the intersection of the support hypothesis and of the
neighbourhood in `D.weight`, three properties of the integrand
$\varphi_h(Zg)=f(g^{-1}p(h)g)\,\omega(g)\,v_h(g)$, where $f$ is the test.

- *Right invariance under $K$.* Let $k\in K$. Since $f$ is the test of the
  twisted unit (`D.test`), `twistedUnit_test_conj` gives
  $f\bigl((gk)^{-1}p(h)gk\bigr)=f(g^{-1}p(h)g)$, and $\omega(gk)=\omega(g)$ by
  `D.unramified`. If $f(g^{-1}p(h)g)=0$, both sides vanish. Otherwise the test
  is nonzero at $g$ and at $gk$, and `D.weight` expresses $v_h(g)$ and
  $v_h(gk)$ as the twisted weights on $a$ of the modified families
  `modified a (D.H g) α (parameters χ c h)` and the same for $gk$. The height
  hypothesis at $l=1$, with $j(1)=1$ and $d(1)=0$, gives
  $\mathcal H(gk)_Q=\mathcal H(g)_Q$ on the chambers. The modified family is
  defined chamber by chamber from these values, so `twistedWeight_congr` gives
  $v_h(gk)=v_h(g)$.
- *Strong measurability.* `continuous_of_rightTranslate_invariant` shows that
  a function on $Z\backslash G$ invariant under right translation by an open
  subgroup $K$ is continuous: its pullback to $G$ satisfies
  $\psi(gk)=\psi(g)$ for $k\in K$, hence is continuous by
  `continuous_of_rightInvariant_openSubgroup`, and $G\to Z\backslash G$ is a
  quotient map. A continuous function is strongly measurable for the Borel
  structure.
- *Support.* If $\varphi_h(Zg)\neq0$ then $f(g^{-1}p(h)g)\neq0$, so $Hg\in T$
  by hypothesis, and the projection of $Zg$ to $H\backslash G$
  (`leftQuotientProjection W.sub`) is $Hg$.

**Membership in `unitTerms`.** For an enumeration
$i$ of the intermediate Levi spaces and families $k,J'$ with the stated
generic equalities, the definition of `unitTerms` is satisfied by the ambient
group $G$ with its instances, the twisted space, the twisted unit, the
subgroups $Z$ and $H$, the Haar measure $dg$, the quotient measure on
$Z\backslash G$, the moving orbit, the deformation, the enumeration, the orbit
measure on $H\backslash G$, the group $C$ with its subgroup and Haar measure,
its quotient measure, the isomorphism $C\simeq H$ and the system `W`. Its three
conditions are the outer descent and the eventual integrability just proved
and the given generic equalities.
