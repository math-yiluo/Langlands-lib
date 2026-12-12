# Comparison with λ-adic étale cohomology and stalks

`LambdaAdicComparisonStatement` states the existence of `ComparisonData P` over
an algebraic closure \(\Omega\) of a finite field \(k\). The coefficients are a
complete characteristic-zero DVR \(\mathcal O\) with finite residue field, its
fraction field \(K\), and a `CoefficientPresentation` \(P\) giving the embedding
of \(K\) into \(\overline{\mathbb Q}_\ell\). The residue characteristic is
\(\ell\), prime to the characteristic of \(k\).

`RealizationData` requires invertibility of `levelUnit` on each finite level
and bounded constructibility of `ambientRealization` on each separated
finite-type scheme over \(\Omega\). It supplies preservation of lisse systems
under inverse image and a natural isomorphism
\[
L f^*\operatorname{realize}(S) \;\simeq\; \operatorname{realize}(f^* S)
\]
for morphisms over \(\Omega\). Its identity and composition equations use
`inverseImageId` and `inverseImageComp` on the étale side and
`boundedConstructibleUpperStarId` and `boundedConstructibleUpperStarComp` on
the pro-étale side. `RealizationData.pullbackCoefficient` transports an actual
map \(f^*S\to T\) into a map \(Lf^*\operatorname{realize}(S)\to
\operatorname{realize}(T)\). `RealizationData.pullbackMap` uses the inverse
isomorphism for the second pullback to transport a map \(f^*S\to g^*T\).

On a proper scheme with structure map \(s\), `cohomologyIso` identifies
\[
\overline{\mathbb Q}_\ell\otimes_K
\bigl(K\otimes_{\mathcal O}\varprojlim_n H^i_{\acute{e}t}(X,S_n)\bigr)
\;\simeq\; H^i\bigl(Rs_!\operatorname{realize}(S)\bigr)
\qquad (i\ge 0).
\]
The left side is `extendedLambdaModules` on the Library cohomology tower,
including the universe lift in the target module category. The right side
uses `boundedConstructibleLowerShriek ℓ (toPoint (Over.mk s))`. `pointGrade`
applies `gradedHom` with shift \(-i\) of the source unit, giving
cohomological degree \(i\). `cohomologyNegative`, `finiteDimensional`, and
`eventuallyZero` state negative-degree vanishing on the pro-étale side and
finite-dimensionality and eventual vanishing over \(K\) on the étale side.

The global comparison is natural in morphisms of coefficient systems.
`CohomologyPullbackCompatible` compares `cohomologyPullback` followed by the
map on cohomology of a coefficient morphism with `proEtalePullback` followed
by the pushforward of `pullbackCoefficient`. `proEtalePullback` uses the
unit of \(Lf^*\dashv Rf_*\), the proper isomorphism \(Rf_!\simeq Rf_*\),
and composition of compactly supported pushforwards. For the finite
geometric étale torsor projection, `cohomologyTrace` compares
`inverseImageTrace` with `proEtaleTrace` after the inverse of `pullbackIso`.
For a torsor `Q` with proof `hQ`, `proEtaleTrace ℓ X Q hQ M` specializes
`proEtaleGaloisTrace` to the action `a ↦ deck Q a⁻¹`. It identifies compactly
supported cohomology on the total space with that of \(Rf_! Lf^* M\),
uses \(Rf_!\simeq Rf_*\) for the finite projection and applies the Galois
covering trace \(Rf_* Lf^* M\to M\). Inversion accounts for the order of
composition of deck transformations.

For \(x:\operatorname{Spec}\Omega'\to X\) with \(\Omega'\) separably closed,
`etaleStalk` takes sections after étale inverse image to the point. These
level sections are the geometric stalks in the form used by the Library's
`localOperator`. `stalkIso` identifies their scalar-extended inverse limit
with degree zero of the derived ordinary pro-étale stalk. `stalkOffZero`
states the vanishing in all other degrees. The isomorphism is natural in
coefficient morphisms, and `stalkPullback` compares the identification of
the stalk at \(f\circ x\) with the stalk of \(f^*S\) at \(x\), using
`inverseImageComp` and `leftDerivedUpperStarComp`.

For the geometric projection `pr` of the Library endpoint, `D.pull pr` for
`D : RealizationData P` sends the model tower \(L\) to a lisse system with
underlying tower \(S=L\ggg\operatorname{inverseImage}(pr,\mathcal O)\).
With `F`, `g₂`, and `g₁` the geometric Frobenius lift and correspondence
legs as over-category morphisms, the pro-étale coefficient maps are
`D.pullbackCoefficient F (ObjectProperty.homMk φ)` and
`D.pullbackMap g₂ g₁ (ObjectProperty.homMk v')`. Here `φ` uses the
endpoint's `frobeniusCoefficient` and `v'` uses its
`correspondenceCoefficient`. `cohomologyEndomorphism` applies to the
proper endomorphism `F` and its `φ`. Together with the pullback and trace
squares it compares the factors of `globalOperator`. With the identity
correspondence this is the pullback and model coefficient map on global
cohomology. On stalks, `stalkPullback` identifies successive pullbacks
with the stalk of the composite, and naturality applies to `φ` and `v'`.
At a fixed point the equality of the two composites identifies the
targets of the stalk composition maps, as in `localOperator`. This also
gives the stalk specialization with the identity correspondence.

Deligne defines the λ-adic cohomology spaces by the inverse limits and
localization in *Rapport sur la formule des traces*, SGA 4½, §§2.8–2.11,
and uses their finiteness in §4.11
(`deligne-1977-sga4-half-cohomologie-etale`). Bhatt and Scholze,
*The pro-étale topology for schemes*, §§6.5 and 6.7, compare the adic
derived limits and étale cohomology and describe passage to rational
coefficients. Their §6.8 gives the constructible comparison
(`bhatt-scholze-2015-proetale-topology`). The equations here express these
comparisons using the Library's pullback, trace, and Frobenius coefficient
map and the Weil Conjectures package's adjunctions and composition maps.
