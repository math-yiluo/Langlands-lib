# Generic isomorphism for the unit group schemes of the spectral order

The module `Langlands.Ngo.LinearSpringer.UnitsGenericIso` derives a generic
isomorphism from the structure of the spectral order \(B\) and its
normalization \(B^\flat\). The inclusion induces a homomorphism of unit group
schemes \(J\to J^\flat\) that becomes an isomorphism after base change from
\(k[[t]]\) to \(k((t))\).

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §3.6 (printed pp. 45–46), describes the linear case using the
unit groups of \(B\), \(B^\flat\) and their common generic algebra. The
opening of §3.8 (printed p. 48) gives the generic identity for the canonical
map to the Néron model used in the comparison of local Picard groups.

## General base change (namespace `Langlands.GroupScheme.FiniteFreeAlgebraUnits`)

Let \(R\) be a commutative ring, \(A,A'\) \(R\)-algebras with finite bases `b`,
`b'`, \(f:A\to A'\) an \(R\)-algebra homomorphism, and `map b b' f` the induced
homomorphism of unit group schemes (module
`Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient`). Let \(R'\) be a commutative
\(R\)-algebra, `WeilGm.baseMap R R'` the map \(\operatorname{Spec}R'\to\operatorname{Spec}R\),
and `baseChangeIso b R'` the isomorphism between the base change of
`groupScheme b` and `groupScheme (b.baseChange R')`.
The naturality lemmas `baseChangeTensorEquiv_map` and
`baseChange_map_comp_baseChangeIso` are in
`Langlands.BruhatTits.IntegralModels.GeneralLinearIwahoriKernel`.

- `isIso_map_of_bijective` shows that a bijective \(f\) induces an isomorphism
  `map b b' f`.
- For a commutative \(R'\)-algebra \(S\) with compatible \(R\)-algebra structure,
  `baseChangeTensorEquiv_map` shows that the identification
  \(S\otimes_RA\cong S\otimes_{R'}(R'\otimes_RA)\) carries \(S\otimes f\)
  to \(S\otimes_{R'}(R'\otimes f)\).
- `baseChange_map_comp_baseChangeIso` shows that the base change of `map b b' f`,
  followed by `baseChangeIso b' R'`, equals `baseChangeIso b R'` followed by
  the unit-group map of \(R'\otimes f\).
- `isIso_baseChange_map_of_bijective` deduces that the base change of
  `map b b' f` along \(\operatorname{Spec}R'\to\operatorname{Spec}R\) is an
  isomorphism whenever \(R'\otimes f\) is bijective.

## The spectral order (namespace `Langlands.Ngo.LinearSpringer`)

Let \(k\) be a field and \(P\) a monic polynomial of positive degree over
\(k[[t]]\) whose image over \(k((t))\) (`genericPolynomial P`) is separable.
The names `B P`, `normalization P` and `orderToNormalization P hP` are those of
`Langlands.Ngo.LinearSpringer.SpectralOrder`. Both results assume
`SpectralOrderStatement` from that module and `SpectralNormalizationStatement`
from `Langlands.Ngo.LinearSpringer.SpectralNormalization`.

- `laurent_map_orderToNormalization_bijective` shows that the map
  \(k((t))\otimes B\to k((t))\otimes B^\flat\) induced by `orderToNormalization`
  is bijective.
- For bases `b` of \(B\) and `b'` of \(B^\flat\) over
  `CommRingCat.of (PowerSeries k)`, `isIso_baseChange_unitsMap` shows that
  the base change of
  `FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)` along
  `Spec.algebraMap (PowerSeries k) (LaurentSeries k)` is an isomorphism.

## Proof

In `isIso_map_of_bijective` the inverse is the unit-group map of the inverse
algebra isomorphism. The lemmas `map_comp` and `map_id` give the two identities.

`baseChange_map_comp_baseChangeIso` is checked on \(T\)-points with
`hom_ext_points`. After `pointsEquiv` both sides are maps of unit groups
\((\Gamma(T)\otimes_RA)^\times\to(\Gamma(T)\otimes_{R'}(R'\otimes_RA'))^\times\).
`baseChangeIso_hom_points`, `pointsEquiv_map` and the naturality of the
base-change adjunction on points reduce the equality to
`baseChangeTensorEquiv_map`, proved on pure tensors.
`isIso_baseChange_map_of_bijective` writes the base change of `map b b' f` as
`baseChangeIso b R'`, then the unit-group map of \(R'\otimes f\), which is an
isomorphism by `isIso_map_of_bijective`, then the inverse of `baseChangeIso b' R'`.

In `laurent_map_orderToNormalization_bijective` the map agrees with
\(\mathrm{id}\otimes\) the linear map of `orderToNormalization`. The ring
\(k((t))\) is the localization of \(k[[t]]\) at the powers of \(t\), hence flat,
and `orderToNormalization` is injective by `SpectralOrderStatement`, so the
map is injective. For surjectivity, `exists_conductor` (module
`Langlands.Ngo.LinearSpringer.DimensionLengthOfSpectral`) gives \(N\) with
\(t^NB^\flat\) contained in the image of \(B\). For a pure tensor
\(s\otimes y\), write \(t^Ny\) as the image of \(c\in B\). Then
\(s\,t^{-N}\otimes c\) maps to \(s\otimes y\). Sums are handled by additivity.

`isIso_baseChange_unitsMap` is `isIso_baseChange_map_of_bijective` with
\(R'=k((t))\) applied to the previous result.
