# Proof of separation for a central maximal split torus

The theorem `centralSplitSeparation` proves `CentralSplitSeparationStatement` from the module
`Langlands.Stabilization.Spectral.CentralSplitSeparation`. Throughout, $G$ is the connected
reductive group of the induction data (`D.hG`) over the number field $F$, and
$i : Z \to G$ is a maximal $F$-split torus that is central in $G$.

## Compactness of the canonical quotient

The private theorem `compact_quotient` shows that `CanonicalQuotient F G` is compact.
`AdelicSiegelFactors.centralSplitCompactQuotient`, the proof of
`CentralSplitCompactQuotientStatement`, applied to $G$ and the central maximal split torus,
gives a compact subset of the norm-one subgroup whose translates by rational points cover it.
This is `HasCompactNormOneRationalCover G`, and `HasCompactNormOneRationalCover.compactSpace`
makes the norm-one quotient `NormOneRationalQuotient F G` compact. The homeomorphism
`canonicalNormOneQuotientHomeomorph` from the norm-one quotient onto the canonical quotient
transports compactness.

## The empty proper family

The private theorem `empty_family` constructs a `ProperFamily D B Empty`. Its fields
`geometric`, `continuous` and `rational` are the three hypotheses of the statement on the
datum $B$: a geometric twist, a continuous twisting character, trivial on the rational points.
Every field indexed by a Levi index or by a pair `Σ l, RegularClass _` is empty.

The remaining field `covers` asks, for every rational parabolic $p : P_0 \to G$ and every
rational Levi $m : M_0 \to P_0$ whose rational image `parabolicLeviRationalImage F p m` is not
the rational subgroup $\Gamma$ of $G(\mathbb{A}_F)$, for a unique index in `Empty`. The proof
shows that no such pair exists.

* `IsMaximalSplitTorus.isIso_parabolic_of_isCentral` shows that $p$ is an isomorphism, since
  the maximal split torus is central.
* `IsRationalLeviSubgroup.isIso_of_isIso_parabolic` then shows that $m$ is an isomorphism.
* The image of $M_0(F)$ under $p \circ m$ lies in $\Gamma$ by naturality of the rational points
  (`AdelicGroupPoints.rational_naturality` for $p \circ m$).
* Every point of $\Gamma$ lies in this image by `AdelicGroupPoints.map_rational_inv_of_isIso`
  for the isomorphism $p \circ m$, which writes a rational point $w$ of $G$ as the image of the
  rational point $(p \circ m)^{-1}(w)$ of $M_0$.

So the rational image equals $\Gamma$, contrary to the assumption, and the covering condition
holds for the empty family.

## Assembly

`traceCriterion`, the proof of `TraceCriterionStatement`, is applied to the empty family at
universe level $0$ of the index type. It gives `ProperInputs.{0}`, the instance `Fintype Empty`,
finite enumerations of the regular classes, and the implication from the two trace hypotheses
to `SeparatesAtEveryLabel`. The two hypotheses hold:

* `CanonicalDiscreteTraceClass D.hG` follows from compactness of `CanonicalQuotient F G` by
  `canonicalDiscreteTraceClass_of_compact`;
* `HasHilbertSchmidtTests` is required for each element of `Empty` and holds vacuously.

For the second conjunct, `ProperFamily.orbitSum` is a finite sum over `R.Pair`, the type of
pairs `Σ l, RegularClass (R.levi l)` with `l : Empty`. Each summand index has a first component
in `Empty`, so `Finset.sum_eq_zero` shows that the sum is zero for every slice, label, level,
finite set of places and integrable test.
