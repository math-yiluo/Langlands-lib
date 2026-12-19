# Spectral normalization from specialization of the defect

`SpectralNormalizationReductionStatement` is the implication
\[
  \texttt{SerreDeltaSpecializationStatement}
    \ \Longrightarrow\ \texttt{SpectralNormalizationStatement}.
\]
Both propositions use the same universe. The premise says that the
additive normalization defect of a generically étale curve cover over
a Noetherian base can only increase under specialization, for arbitrary
geometric lifts and normalizations.

This reduction separates the specialization argument from the
normalization construction in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §5.1, pp. 90–91,
especially Definition 5.1.1, Proposition 5.1.2 and the discussion
following it. The conclusion uses the hypotheses of
`SpectralNormalizationStatement`. Over a finite type parameter scheme
\(A\) over a field \(k\), the map \(Y\to A\times_k X\) over \(A\)
satisfies `IsGenericallyEtaleCurveCover`. The reduction proves the
geometric fibre assertions, constructs the universal normalization
and its invariants, and uses the premise to prove closedness of the
upper levels of the defect on \(A\).

## Geometric fibres and the universal family

`spectralNormalization_of_serreDeltaSpecialization` first identifies the
structure map of \(Y\) with the composite through \(A\times_k X\).
The base \(A\) is Noetherian. `IsGenericallyEtaleCurveCover.reducedCurveFamily`
gives a reduced curve family after every base change. Over a field,
the inclusion of the fibre at the unique point is an isomorphism, so
we obtain reducedness as well as projectivity. To check purity, take a
generic point of any irreducible component of the geometric cover.
Flatness takes it to a component generic point of the base curve,
whose closure has dimension one by purity after field extension.
In `pointClosureFiberDimension` the remaining term is zero because
the fibre of the finite map is discrete and the closure in it is nonempty.

`normalizationGeometricPoints` gives existence of normalizations at
geometric points and identifies every such normalization as an ordinary
curve normalization. `normalizationModuli` supplies a universal family
\(M\) over a separated finite type map \(p:B\to A\). Its source is
projective over \(B\) by finiteness of the normalization morphism
(`simultaneousNormalizationFibers`) and projectivity of the pulled
back curve. The composite from \(B\) to the ground field is of finite
type, and `normalizationGeometricPoints` gives bijectivity of \(p\)
on geometric points.

## Two locally constant functions on the normalization space

`normalizationComponents` supplies a finite étale scheme \(T\) over
\(B\). On each geometric fibre the induced map from the normalized
curve is surjective and identifies precisely points in the same
connected component. Passing to the quotient identifies the component
set with the points of the fibre of \(T\). These form a finite discrete
space over an algebraically closed field, so every point is closed and
corresponds to a section. `FiniteEtale.natCard_sections_eq_homFinrank`
and base change for the rank identify the component count with the
locally constant rank of \(T\to B\), viewed in \(\mathbb N\cup\{\infty\}\).

`SpectralNormalization.exists_spectralDelta` defines \(\delta(a)\)
using a normalization over an algebraic closure of the residue field
of \(a\). Every other geometric lift of \(a\) factors through this
one by `exists_comp_componentCountGeometricPoint`. The formula
`serreDelta_eq_local_rank` over the chosen algebraically closed field
therefore gives the same value for every lift and every ordinary
normalization, as required by `IsSpectralDelta`.

If \(b\) specializes to \(c\) in \(B\), both points lift to
\(\operatorname{Spec}\mathcal O_{B,c}\). Universality gives a
normalization family over this local scheme. The same local formula
identifies \(\delta(p(b))\) and \(\delta(p(c))\) with the rank of a
single module. This proves equality along specializations in \(B\)
without using the premise of the reduction.

## Closed sets from images of generic points

For a surjective morphism \(p:B\to A\) with \(B\) Noetherian, let
\(S\subset A\) be stable under specialization and \(p^{-1}S\) stable
under generalization. `closed_of_generic_images` proves
\[
  S=\bigcup_{\eta\in\operatorname{Gen}(B),\ p(\eta)\in S}
       \overline{\{p(\eta)\}},
\]
where \(\operatorname{Gen}(B)\) consists of the generic points of the
irreducible components. Indeed, lift a point of \(S\) and choose a
component containing the lift. Its generic point still lies above \(S\),
and its image specializes to the original point. The reverse inclusion
uses stability under specialization. There are only finitely many
components, so \(S\) is closed.

`SpectralNormalization.locallyConstant` applies this argument to the
identity of \(B\) and the complements of arbitrary inverse images under
\(\delta\circ p\). The equality along specializations proves both
stability conditions. Thus \(\delta\circ p\) is locally constant with
finite range by quasi-compactness. Surjectivity on geometric points
implies surjectivity on points by lifting the chosen geometric point
over each \(a\), so \(\delta\) also has finite range.

Finally the premise applied to the chosen geometric points and their
normalizations gives \(\delta(a)\leq\delta(a')\) whenever \(a\)
specializes to \(a'\). Thus \(S_d=\{a\mid d\leq\delta(a)\}\) is
stable under specialization and its preimage in \(B\) is stable under
generalization by the rank comparison. The same argument with \(p\)
proves \(S_d\) closed. The exact stratum \(S_d\setminus S_{d+1}\)
is consequently locally closed.
