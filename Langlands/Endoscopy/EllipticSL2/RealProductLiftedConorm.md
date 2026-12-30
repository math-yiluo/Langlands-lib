# Lifted expansions for fixed global functions at conorms

Take a number field $K$, a finite set of finite places with coordinate window $W$, and a finite tuple of distinct real places where $d$ is nonsquare. Fix real unit parameters $a,t$, real group Haar measures $\mu$ with the Borel structure, measures $dt$ on the measurable real tori, central tuples $z(j)$ with zero imaginary coordinates, and signed Jordan measures $A$. Use a real test presentation $E$ at each selected place. Fix lifts $\sigma(v)$ of the real components of each rational regular row $v$, units $Q(v)$, and lifts $\kappa(k)$ of the central tuples $z(\pi(k))$.

## Orbital decompositions

For the global data of `OrbitalAverage`, fix measures $m$, a group test $f$ and one endoscopic function $g$. Let $P(l),T(l)$ be finite sums of source and lifted tests indexed by the positive twisted centre. `LiftedConormExpansion` requires two identities for an admissible triple $U$ and target orbital data $R$ at a rational point. For **every** $l$,

* the orbital integral of `translate l f` at the marked pair of $U$ equals the sum of `sourceExpansion` against $P(l)$,
* the orbital integral of `shift B D (m.n l) g` at $R$ equals the sum of `liftedExpansion` against $T(l)$.

The source coefficients $b,p$ and target coefficients $b',c$ are fixed throughout these identities. The functions $f,g$ are fixed as well. `LiftedConorms` asks for such coefficients at every linked pair and every choice of target orbital data, including singular cases. It also requires
\[
 (\operatorname{traceRow})_* b = (\operatorname{traceRow})_* \tilde b',\qquad
 \operatorname{CalibratedOrbits}(p,\tilde c),
\]
where $\tilde b'(v)=b'(v)Q(v)\omega(\sigma(v))$ and $\tilde c_k=\omega(\kappa(k))c_k$ for the presentation weight $\omega$. `traceRow` retains the finite local points and real half traces. Calibration collects the weighted masses over each central tuple and uses the signed transfer factors and Jordan scales at each finite point. The two projection conditions on the lifts are explicit hypotheses of the comparison theorems.

## Proof and scope

`liftedConormExpansion_iff` applies `liftedExpansion_eq` and pushes each target combination through `descendPair`. `LiftedConorms.iff_torusConorms` follows by `torusConorms_iff_conormExpansion`. Its reverse implication uses reciprocal row factors and surjectivity of singular mass scaling to recover coefficients on the prescribed lifts.

Now assume $W$ open, at least one selected real place, $d$ nonsquare over $K$ and `LiftedAgreement` of $P(l),T(l)$ at every $l$. The ordinary regular agreement of the descended sums gives `LiftedConorms.iff_quadraticConorms` by `TorusConorms.iff_quadraticConorms`. Applying `QuadraticConorms.direct` gives `MatchesTranslates`. With `OrbitalAverage.Inputs`, connected reductivity, the quasi-semisimple and split regular hypotheses, elliptic measures and both test-function hypotheses, `OrbitalAverage.averaged` gives `LiftedConorms.averagedMatching`.

`matchesTranslates_iff_liftedCoefficients` assumes in addition Haar torus measures, distinct central tuples and a family of regularly agreeing combinations whose translated source combinations span the full complex space of formal finite source sums. Each linked pair with orbital data must admit one expansion common to this family. Matching of all corresponding translates throughout the family is then equivalent to the two coefficient conditions for **every** such common expansion. Necessity follows by descent and `ConormExpansion.compatible_of_matching`. For sufficiency choose one common expansion and apply `LiftedConorms.matchesTranslates` to each member. These results do not construct the global functions or supply the orbital decompositions.
