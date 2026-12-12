# The package correspondence attached to the Frobenius twist

The geometric torsor \(P\) supplies the support over the geometric base
point and the exceptional leg \(c_1'\). The ordinary leg is \(F^j\circ
c_2'\). `packageCorrespondenceOfPullbackMaps` uses the ordinary pullback
composition isomorphism and applies \(c_2'^*\) to the Frobenius
coefficient map, then the second-leg coefficient map. Its final factor
`torsorUpperStarToUpperShriek` is the mate of the Galois covering trace
under \(R c_{1!}'\dashv R c_1'^!\). The finite geometric torsor gives
the Galois action by inverse deck transformations as in
`ProEtaleTorsorGaloisAction`. In Varshavsky's convention this twists the first leg of
an ordinary-to-exceptional coefficient map. [Varshavsky, §§1.1.1, 1.1.6 and 2.2.1](https://arxiv.org/abs/math/0505564v2)

`packageFixedPointsEquiv` uses the commutative triangle of a rational
point over the base point to recover the structure equation of
`fixedPoints`. Associativity identifies agreement of the package legs
with the equation \(c_1'(y)=F^j(c_2'(y))\).

## Comparison with the lisse system

`packageCorrespondence` takes the geometric system \(S\) and its two
coefficient maps. In `FrobeniusCorrespondencePackageStatement`, \(S\)
is the inverse image of the lisse reduction system \(L\) along the
geometric fibre projection. The coefficient maps are the
`frobeniusCoefficient` and `correspondenceCoefficient` used in
`FrobeniusCorrespondenceLefschetzStatement`. `LambdaAdicRealization.RealizationData`
attaches the bounded constructible pro-étale object \(\mathcal K\) to \(S\).
Its pullback comparisons carry \(\varphi\) and \(v'\) to the maps used
in `packageCorrespondenceOfPullbackMaps`. The scalar embedding of the
fraction field \(K\) into \(\overline{\mathbb Q}_\ell\) is
`LambdaAdicRealization.CoefficientPresentation.embedding`.
The inverse-limit and rationalization convention is that of SGA \(4\frac12\),
Rapport, §§2.9–2.11, pp. 84–85.
[Deligne, *Cohomologie étale*](https://link.springer.com/book/10.1007/BFb0091516)

The proper model gives a proper geometric fibre, and the finite
torsor projection makes the support proper over the geometric field.
The twisted ordinary leg is therefore proper as a morphism between
schemes over that field. In the adjunction description of
`Correspondence.globalOperator`, pullback along the twisted leg
followed by \(u\) and the counit corresponds to pullback by \(F^j\)
with \(\varphi\), pullback by \(c_2'\) with \(v'\), and trace along
the finite étale projection. This is the global composition of
Varshavsky §1.1.7(a), in the package's order of the legs.
[Varshavsky, §1.1.7(a)](https://arxiv.org/abs/math/0505564v2)

The degreewise equality in `FrobeniusCorrespondencePackageStatement`
intertwines the extended `globalOperator` with the map induced by
`Correspondence.globalOperator` on compactly supported cohomology.
It uses `LambdaAdicRealization.ComparisonData.cohomologyIso`. In degree
\(i\), `pointGrade` takes the graded Hom from the unit shifted by \(-i\).
The global trace clause gives a bound \(N\) beyond which the
`lambdaSpace` spaces vanish. It identifies the categorical trace with
the image of
\[
\sum_{i=0}^{N-1}(-1)^i\,
  \operatorname{tr}\bigl(T_i\mid
    K\otimes_{\mathcal O}\varprojlim_r H^i(X,S_r)\bigr),
\]
where \(T_i\) is induced by `globalOperator`. Scalar extension preserves
linear trace. The alternating trace on the package side uses the
bounded cohomology of the complex on the point and the negative-degree
vanishing in the comparison data.

The local equality applies to each fixed rational point and each
contracting open restriction of the support containing that point.
It identifies the categorical trace of `Correspondence.contractingStalkMap`
with the image of `lambdaTrace K (localOperator …)` at the corresponding
Library point. The lisse stalk comparison puts the realized stalk in
degree zero. Along the two legs the stalk identifications transport the
composite of \(\varphi\) and \(v'\) to the local coefficient map.
Both categorical trace equalities use `padicAlgClUnitEndRingHom` to
express the scalar in the endomorphism ring of the tensor unit on the
point.
[Varshavsky, §§1.1.9 and 1.2.2(b), Theorem 2.1.3](https://arxiv.org/abs/math/0505564v2)

## Use in the Lefschetz formula

`EtaleFirstLegFrobeniusContractingStatement` gives the contracting
support restrictions for a positive power, the finite fixed-point
set, and the equality of each original point local term with its
restricted local term. This is the étale-leg case of Varshavsky's
contraction estimate. The local computation is governed by Varshavsky
Definition 2.1.1 and Lemma 2.2.3, and Corollary 2.2.4(b) applies in
ramification degree one. The reduced fixed point gives the
multiplicity-one stalk contribution as in SGA \(4\frac12\), Rapport,
Remarque 3.6, p. 88.
[Varshavsky, §§2.1.1, 2.2.3 and 2.2.4](https://arxiv.org/abs/math/0505564v2),
[Deligne, *Cohomologie étale*](https://link.springer.com/book/10.1007/BFb0091516)

On each contracting restriction,
`Correspondence.restrict_traceClass_eq_pushforward_of_isContractingAt`
and `Correspondence.integral_traceClass_ofEnd` identify the point
local term with the categorical stalk trace. The finite family of
open and closed point pieces then gives the sum of those traces as the
global trace by `Correspondence.trace_globalOperator_eq_sum_localTerm`.
The two trace comparisons and the fixed-point equivalence transport
that equality to the scalar extensions of the two sides of
`FrobeniusCorrespondenceLefschetzStatement`. Injectivity of the scalar
identifications gives the equality over \(K\).
[Varshavsky, Corollary 1.2.6 and Theorem 2.1.3](https://arxiv.org/abs/math/0505564v2)
