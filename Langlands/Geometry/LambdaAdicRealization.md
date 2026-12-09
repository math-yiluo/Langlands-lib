# Pro-étale realization of a λ-adic reduction system

`CoefficientPresentation ℓ 𝒪 K` describes a scalar embedding using a finite
intermediate field \(E\) of \(\overline{\mathbb Q}_\ell/\mathbb Q_\ell\). It
identifies \(K\) with \(E\) and \(\mathcal O\) with the valuation ring
\(\mathcal O_E\). The commuting square uses the given `algebraMap 𝒪 K` and the
inclusion \(\mathcal O_E\hookrightarrow E\). `CoefficientPresentation.embedding`
is the composite \(K\simeq E\hookrightarrow\overline{\mathbb Q}_\ell\).
`CoefficientPresentation.condensedMap` is the composite of the package's
condensed integral-to-field map and its finite-subfield inclusion into
`Profinite.padicAlgClRingObj ℓ`. `rationalizationMap` is the pullback of that
map to the small pro-étale site.

For a scheme \(X\), `discreteLevel` first applies the Library's
`EtaleCoefficientUniverseLift.sheafLift` and the package's
`ProEtale.comparisonUpperStar`, the inverse image \(\nu^*\) from the étale to the
pro-étale site. The equivalence of integer rings transports the module
structure, and `Sheaf.modConstRingSheafEquivalence` views the result as a
module object over the discrete constant ring sheaf. `integralLevel` extends
scalars along the canonical map from this discrete ring sheaf to the pullback
of the condensed ring of integers. `levelUnit` is the unit of extension and
restriction along this map. For a finite level the expected identification
with \(\nu^*\) is the invertibility of this unit. The coefficient map retains
the topology of \(\mathcal O_E\), while each finite quotient level carries its
discrete topology. The proof of multiplicativity uses the same constant-sheaf
maps as `ProEtale.constRingSheafToCondensedRingObj` in the Weil Conjectures
package at `a25955cde4f85f67bef3149a6efc3efe20c22132`.

`integralLimit` applies the actual limit functor to the resulting pro-étale
tower. For a lisse reduction system the pulled-back transitions are surjective,
and repleteness gives the adic derived limit in degree zero. The definition
`ambientRealization` places the ordinary limit in degree zero and applies
derived extension of scalars along `rationalizationMap`. `realizationFunctor`
restricts its domain to `IsLisseReductionSystem` and its range to the
package's bounded constructible category once the bounded constructibility
predicate is supplied. In particular, maps of reduction systems act via
whiskering, the map of the limit, and the derived extension-of-scalars
functor. `systemPullback` lifts the Library `EtaleInverseImage.inverseImage`
to lisse systems when given preservation of lisse systems.

For towers of modules, `lambdaModules K` is the functor on the Library's
`lambdaSpace K` with transition on maps given by `limMap` followed by base
change. `extendedLambdaModules` tensors this \(K\)-vector space along the
chosen embedding and lifts its universe to that of the package's point-module
functors.

The inverse limit and inversion of the maximal ideal are the constructions of
Deligne, *Rapport sur la formule des traces*, SGA 4½, §§2.8–2.11, printed
pp. 84–85 (`deligne-1977-sga4-half-cohomologie-etale`). The pro-étale realization
uses Bhatt and Scholze, *The pro-étale topology for schemes*, Definition 6.5.1
and Lemmas 6.5.3, 6.5.9 and 6.5.11 for completeness and the finite-level
comparison, Theorem 6.7.1 and §6.7 for integral and rational coefficients, and
§6.8 for constructible complexes (`bhatt-scholze-2015-proetale-topology`).
