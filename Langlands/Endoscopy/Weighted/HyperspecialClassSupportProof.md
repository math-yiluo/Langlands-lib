# Proof of support on the twists meeting the hyperspecial coset

`Langlands.Endoscopy.Weighted.Unramified.hyperspecialClassSupport` proves
`Unramified.HyperspecialClassSupportStatement` of the module
`Langlands.Endoscopy.Weighted.HyperspecialClassSupport`. That statement
specializes the support argument of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 153, (1), as explained in
[the statement](HyperspecialClassSupport.md). The proof combines four
results of the Library:

- `transportedTwist` (`TransportedTwistStatement`): rationality of
  \(y\eta y^{-1}\);
- `twistedJordan` (`TwistedJordanStatement`): transport of a twisted
  Jordan decomposition by conjugation;
- `jordanSupport` (`JordanSupportStatement`): extraction of the
  prime-to-\(p\) factor in a twisted unit;
- `leviUnitClassStatement_holds` (`LeviUnitClassStatement`): the Levi
  projection (1).

It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Notation: \(j\) is `twistRationalMap F G`, \(o\) is `T.origin`, \(\eta\) is
`T.base`, and \(C=j(G(F))\,o\) is the rational coset. The ambient data are
`P.R`, with hyperspecial subgroup \(K\) (`P.R.measure.K`), chosen point
\(\dot\delta\) (`P.R.point`) and hyperspecial coset
\(\tilde K=K\dot\delta\) (`P.R.coset`). For `L : RationalLevi P T`, the
chart is the map `L.point` and \(f\) is the group map `L.f`; \(\beta(g)\)
stands for `rationalPoints.map T.β.asIso.hom g`. Conjugation follows
`TwistedSpace.conj`, \(g\cdot x=g^{-1}xg\), and `TwistedSpace.conj_mul`
gives \((xy)\cdot p=y\cdot(x\cdot p)\).

## Auxiliary lemmas

The lemmas are in the namespace
`Langlands.Endoscopy.Weighted.Unramified.HyperspecialClassSupport`.

For arbitrary twisted spaces:

- `left_mem_twistedCoset_iff`: \(go\in Ho\) if and only if \(g\in H\),
  because left coordinates are unique.
- `realization_comm`: in a `TwistedRealization` \((i,k)\), one has
  \(k(\delta)\,i(g)=i(\mathrm{ad}_\delta g)\,k(\delta)\).
- `pow_left`: suppose \(\mathrm{ad}_\delta\) preserves a subgroup \(K\) and
  \(c\in K\). Then for each \(n\) there is \(d\in K\) with
  \(k(c\delta)^n=i(d)\,k(\delta)^n\). The proof is by induction on \(n\):
  at each step `realization_comm` moves \(k(\delta)\) past \(i(d)\) and
  replaces \(d\) by \(c\,\mathrm{ad}_\delta(d)\). The calculation is the
  same as the private `pow_in_coset` of the module
  `Langlands.Endoscopy.Weighted.JordanSupportProof`, with the twisted
  unit replaced by this preservation hypothesis.

For the ambient data `R : Ordinary A`:

- `ad_point_mem` and `ad_mem`: \(\mathrm{ad}_{\dot\delta}\) preserves \(K\),
  by the field `normalizes`. So does \(\mathrm{ad}_\delta\) for each
  \(\delta=c\dot\delta\in\tilde K\): by `TwistedSpace.ad_left` it is
  \(\mathrm{ad}_{\dot\delta}\) followed by conjugation by \(c\in K\).
- `right_point_subset`: \(\dot\delta K\subseteq K\dot\delta\), since
  \(\dot\delta g=\mathrm{ad}_{\dot\delta}(g)\,\dot\delta\).
- `power_of_exists`: suppose some \(\delta_0\in\tilde K\) has
  \(k(\delta_0)^n\in i(K)\) for an \(n>0\) prime to \(p\). Then every
  \(\delta\in\tilde K\) has \(k(\delta)^n\in i(K)\) with the same \(n\).
  Indeed write \(\delta=c\delta_0\) with \(c\in K\) and apply `pow_left`
  at \(\delta_0\).
- `conj_mem_coset_of_jordan`: assume the power condition holds throughout
  \(\tilde K\) and \(\delta=u\zeta\) is a twisted Jordan decomposition
  (`IsTwistedJordan`). If \(g\cdot\delta\in\tilde K\), then
  \(g\cdot\zeta\in\tilde K\). The proof builds the `TwistedUnit` with
  subgroup \(K\) and origin \(\dot\delta\), whose test is nonzero exactly
  on \(\tilde K\). It transports the decomposition to
  \(g\cdot\delta=(g^{-1}ug)(g\cdot\zeta)\) by the second part of
  `twistedJordan`. The extraction part of `jordanSupport` then puts
  \(g\cdot\zeta\) in the unit.

For rational points:

- `twistRationalMap_natural`: \(j\) is natural for morphisms of group
  schemes. This follows from `rationalCoeffEquiv_map` and
  `affinePointsTarget_naturality`.
- `twistRationalMap_mem_fixedGroup`: \(j(g)\) is fixed by the absolute
  Galois group, by `GaloisPoint.conjugate_extend`.

For a rational Levi chart `L : RationalLevi P T`:

- `origin_mem`, `left_mem`, `right_mem`: \(o\in C\), and \(C\) is stable
  under left and right translation by \(j(G(F))\). For the right
  translation write \(x=j(h)o\). Then
  \(x\,j(g)=j(h)\,\mathrm{ad}_o(j(g))\,o\), and `T.originAction` with
  `twistRationalMap_natural` gives
  \(\mathrm{ad}_o(j(g))=j(\beta(g))\).
- `point_left`: the chart sends \(j(g)o\) to
  \(f(g)\dot\delta\), by `L.left` and `L.origin`.
- `image_point`: the chart maps \(C\) onto \(M\dot\delta\), by
  `point_left` and `L.image`.
- `point_mem_coset_iff`: for \(x=j(g)o\in C\), the image of \(x\) lies in
  \(\tilde K\) if and only if \(f(g)\in K\), by
  `left_mem_twistedCoset_iff`. By `L.intersection` this means
  \(g\in\mathcal G(\mathcal O_F)\), which says \(x\in\) `T.unit`. For
  the converse, a representation \(x=j(g')o\) with \(g'\) integral gives
  \(f(g')\dot\delta=f(g)\dot\delta\) after applying the chart, so
  \(f(g)=f(g')\in K\). Injectivity of \(j\) is not needed.
- `conj_mem_and_point`: for \(x\in C\), the conjugate \(j(g)\cdot x\)
  lies in \(C\) and its image is \(f(g)\cdot\) (image of \(x\)). Here
  \(j(g)\cdot x\) is \(j(g^{-1})x\) translated on the right by \(j(g)\).
  Apply `left_mem` and `right_mem`, then `L.right` and `L.left`.

## The proof

The first three conjuncts are `image_point`, `point_mem_coset_iff` and
`conj_mem_and_point`. Given a realization \((i,k)\) with
`AmbientUnitPosition`, the power condition on all of \(\tilde K\) is
`power_of_exists` applied to the field `power`.

For the survival criterion, let \(y\in Y_\eta\) and put
\(\xi=y\eta y^{-1}\), which is `B.conj y⁻¹ T.base`. Let \(\zeta\) be the
image of \(\xi\) under the chart. Assume \(\delta=u\zeta\) is a twisted
Jordan decomposition and \(h\cdot\delta\in\tilde K\) for some \(h\). The
first conjunct of `transportedTwist` gives \(\xi\in C\), so
\(\zeta\in M\dot\delta\) by `image_point`. Apply
`leviUnitClassStatement_holds` with these data:

- the subgroups \(K\), `pos.U` and `P.M`, and the origin \(\dot\delta\);
- the good position hypotheses `right_point_subset`, `pos.stableU`,
  `pos.stableM`, `pos.normalizes`, `pos.iwasawa` and `pos.projection`;
- \(\delta_0=\zeta\);
- the hypothesis on conjugates, which is `conj_mem_coset_of_jordan` with
  \(p\) prime by `residueChar_prime`.

It yields \(m\in M\) with \(m\cdot\zeta\in(K\cap M)\dot\delta\). By
`L.image`, \(m=f(g_0)\) for a rational \(g_0\). By `conj_mem_and_point`,
\(j(g_0)\cdot\xi\) lies in \(C\) and its image is \(m\cdot\zeta\), which
lies in \(\tilde K\). By `point_mem_coset_iff`,
\(j(g_0)\cdot\xi\in\) `T.unit`. Finally
\(j(g_0)\cdot\xi=(y^{-1}j(g_0))\cdot\eta\) by `TwistedSpace.conj_mul`,
and \(y^{-1}j(g_0)=(j(g_0^{-1})\,y)^{-1}\). Hence the Galois fixed
element \(j(g_0^{-1})\) witnesses `twistSurvives`: it is the inverse of
the lifted Levi conjugator.
