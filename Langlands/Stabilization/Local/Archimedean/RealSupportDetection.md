# Distributional support and compact real classes

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.13 (3) and IX.5.14, printed pp. 1084–1085, deduce compactness of the rational theta class from the support bound on the compact weighted integral and the evaluation identity after (5). `RealSupportDetectionStatement` isolates this implication in fixed Haar coordinates.

`RealLevi` packages a real group with its twist, the source orbital data and orbital theorem, and a smooth height $H$ formed from invariant rational characters and a shift. The family of translations `r` preserves $H$. In the application the translations implement the finite compact types. The abstract family need not be a group action. `tests` uses the compact tests with finite translates and their regular source integrals, as in [RealCompactSupport](RealCompactSupport.md). `Iac` uses the common kernel of the same regular forms after all height cutoffs. `finiteClasses` consists of the classes having an almost compact representative with finite translates.

The linear map $j$ from the compact quotient to `Iac` agrees with inclusion on compact tests (`Includes`). Let $S$ be a subspace of linear forms on compact tests containing the regular source forms. For $q$ in `Iac`, `EvaluatedBy q F` means that for **every** representative $f$ of $q$ and every $\delta\in S$,
$$
 F(\delta)=\delta((b\circ H)f)
$$
whenever the smooth compactly supported $b$ is one near each point of $H(\operatorname{supp}\delta)$. Here `orbitalTestSupport` is the distributional support detected by tests in arbitrarily small neighborhoods. This evaluation property is a hypothesis.

* Suppose $q$ has finite translates in the above sense and $F$ satisfies `HasRealOrbitalBound` from [RealCompactIntegral](RealCompactIntegral.md). Thus $F$ vanishes on distributions supported away from the twisted conjugates of some compact set. Then $q\in\operatorname{range} j$.
* If $q=0$, then $F(\delta)=0$ for every $\delta$ whose support has finite height image. This gives the last vanishing deduction of IX.5.14 when applied to orbital distributions with that property.

The first part needs only the regular forms in $S$ for detection. The statement does not construct the evaluation pairing or prove support bounds for weighted integrals.
