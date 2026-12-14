# The discrete-series embedding of a tempered Hilbert representation

`temperedDiscreteSeriesEmbedding` proves
`TemperedDiscreteSeriesEmbeddingStatement` by applying
`temperedDiscreteSeriesEmbeddingReduction`. The group consists of the
full real points of a connected reductive group. The hypothesis gives
inner type by `connectedRealPointsInnerType`. The argument retains the
action of the full maximal compact subgroup throughout.

The source is Langlands, *On the classification of irreducible
representations of real algebraic groups* (1973), §4, Lemma 4.10,
UBC typeset pp. 75–76. Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 8.53(a), (c), printed pp. 260–261, gives
the comparison for connected linear groups with compact centre.
The proof here obtains Hilbert occurrence directly from the
\(L^p\) hypotheses on the norm-one group.

## Extracting a parabolic evaluation

The integrability criterion in `coefficientAsymptotics`, applied
for every \(p>2\), gives nonpositive real parts on the closed minimal
chamber. `temperedCommonFaceData` chooses a maximal zero face using the
active exponents of all Harish-Chandra coefficients together. One
coefficient has a neutral exponent there. Fix its test vector and
choose an open ray separating its neutral exponents and preserving a
nonzero term of highest degree.

`faceRayHighestCoefficientMap` propagates the bound on degree and top
frequencies by parabolic generation. Weighted samples extract the same
frequency and degree for every source vector. This gives a nonzero
linear map to functions on the zero Levi. The common samples preserve
the compact translation identities. Differentiation on the zero Levi
intertwines the Lie actions, and opposite nilradical derivatives have
zero neutral terms by contraction. On the split algebra the derivative
acts by \(\nu-\rho_P\), with \(\operatorname{Re}\nu=0\). Since
\(\rho_{P^{\mathrm{op}}}=-\rho_P\), these are precisely the identities
for normalized induction from the opposite parabolic, as in Langlands
(4.8) and (4.12).

## From transverse decay to the Hilbert embedding

Regrouping the minimal expansion along the face gives a complementary
chamber expansion of every extracted coefficient. Maximality gives the
strict transverse bound of (4.14) through `faceRayTransverseDecay`.
The ambient infinitesimal character gives a common cofinite central
annihilator, and the compact relations give bifiniteness.
`zeroLeviExpansionSquareIntegrability` applies the scalar criterion
at \(p=2\) and transports the result to Haar measure on the zero Levi.

The central equations and fixed left compact relations cut out an
admissible closed subrepresentation of the right regular representation.
Passing to \(L^2\) classes preserves nonvanishing because the functions
are continuous. Projecting to an irreducible summand with nonzero
evaluation preserves the covariance identities. Its embedding in the
regular representation gives square-integrable coefficients.
On the norm-one group of the zero Levi, `discreteCoefficientCuspidality`
makes the inverse diagonal coefficient of a nonzero compact-finite vector
in a discrete series a cusp form. Its value at the identity is the squared
norm of the vector. If there were no compact Cartan, `cuspidalVanishing`
would force this coefficient to vanish identically. Thus a compact
Cartan exists. The reduction uses these two results in
`zeroLeviVanishingCriterion` to establish the discrete-series criterion
for this zero Levi and hence cuspidality of the inducing parabolic.

`discreteSeriesFromFaceCoefficient` uses parabolic Frobenius reciprocity
and globalization of the resulting Harish-Chandra intertwiner to obtain
the complex-linear isometric embedding intertwining every group element.
