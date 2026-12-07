# Rational structure on the full similitude comparison

This module gives the relative cohomology of the full archimedean
similitude pair, with fixed automorphic forms of a positive scalar
character, a rational structure that commutes with the double-coset
operators. The target is the scalar extension to \(\mathbb{C}\) of a
finite-dimensional `K`-vector space. The operators on that space are
`K`-linear.

The data are division data `D` with Harris signature charts `C` of rank
\(r + 1\), a compact open level \(U\) in the finite adelic points, a
character \(\chi\) of the positive real scalars, and an algebraic
representation `ρ` of the similitude group over a field `K` with maps
\(\mathbb{Q} \to K \to \mathbb{C}\), on a finite-dimensional `K`-vector
space \(W\). Write \(\tau\) for the real-point coefficient representation
`coefficientRepresentation ρ` on \(\mathbb{C} \otimes_K W\), and
\(W(\chi^{-1})\) for `coefficientCharacterVectors` of the positive real
scalar stabilizer `positiveRealScalarStabilizer C` with the inverse
character.

## Vanishing for zero coefficients

`subsingleton_relativeCohomology_of_subsingleton` states that relative
cohomology of any Harish-Chandra pair with coefficients in a zero space
is zero: all cochains with values in a zero space are equal.

## Functoriality of normalized sections

For representations \(P_1, P_2\) of \(G(\mathbb{Q})\) over a field `k` of
characteristic zero, `normalizedLevelSectionsMap U φ` composes sections
pointwise with an intertwiner \(\varphi : P_1 \to P_2\). It is an
intertwiner of the normalized section representations
`normalizedLevelSections U`. `normalizedLevelSectionsMap_apply` gives its
value at a point of `NormalizedLevelSet U`. `normalizedLevelSectionsIso`
is the same construction for an isomorphism.

`normalizedLevelCohomologyHecke_sectionsMap` states that the map induced
on group cohomology by `normalizedLevelSectionsMap U φ` commutes with the
double-coset operators `normalizedLevelCohomologyHecke U _ q g`. The
proof is the pointwise identity `normalizedLevelHecke_pointwise` at the
level of section representations, followed by functoriality of group
cohomology.

## The rational coefficient representation

`coefficientRationalRep ρ` is the representation of \(G(\mathbb{Q})\) on
\(W\) over `K` in which \(\gamma\) acts by `ρ.rationalAction` at its
diagonal point in \(G(K)\).

`coefficientRepresentation_diagonalPoints_tmul` and
`coefficientRepresentation_diagonalPoints` state that \(\tau\) at the
real diagonal point of \(\gamma\) is the scalar extension to
\(\mathbb{C}\) of this action:
\[
  \tau(\gamma)(a \otimes w) = a \otimes \rho(\gamma) w .
\]
The proof uses that the real diagonal point maps to the complex diagonal
point, which is the image of the `K`-diagonal point
(`AlgebraInvolution.pointsMap_diagonalPoints`, `towerPoints_diagonalPoints`),
and that the action of an algebraic representation on such a point is the
scalar extension of its action over `K` (`act_diagonalPoints`).

`coefficientRationalIso ρ e` is the resulting isomorphism, for a complex
linear isomorphism `e` from \(\mathbb{C} \otimes_K W\) to a normed
finite-dimensional space \(V\), between the normalized rational
coefficient representation `normalizedRationalCoefficientRep τ e` and the
scalar extension `(repExtendScalars K ℂ _).obj (coefficientRationalRep ρ)`.
Its underlying maps are \(e^{-1}\) and \(e\).

## The comparison

`coefficientRationalScalarEquiv C ρ U hD i` is the scalar comparison
\[
  \mathbb{C} \otimes_K H^i(G(\mathbb{Q}), \mathrm{Sect}_U(W))
  \to H^i(G(\mathbb{Q}), \mathrm{Sect}_U(\mathbb{C} \otimes_K W)),
\]
`sectionsScalarComparison` for `normalizedLevelSections U`, as a linear
equivalence. Its bijectivity is `normalizedLevelSections_scalarComparison`,
which uses the division hypothesis `hD`.

`normalizedFullToRationalCohomology D C ρ χ U e htop hD i` assumes
`htop`: \(W(\chi^{-1}) = \top\). It maps
`automorphicCharacterLevelCohomology` of degree \(i\) to
\(\mathbb{C} \otimes_K H^i(G(\mathbb{Q}), \mathrm{Sect}_U(W))\) and is the
composite of

1. `normalizedFullToSectionCohomology`, into group cohomology of the
   normalized sections of `normalizedRationalCoefficientRep τ e`;
2. the map on group cohomology induced by
   `normalizedLevelSectionsMap U (coefficientRationalIso ρ e).hom`;
3. the inverse of `coefficientRationalScalarEquiv`.

`normalizedFullToRationalCohomology_injective` proves injectivity.
Step 1 is injective by `normalizedFullToSectionCohomology_injective`,
step 2 is induced by an isomorphism, and step 3 is a linear equivalence.

`normalizedFullToRationalCohomology_hecke` states that for every finite
adelic point \(g\) and every class \(c\),
\[
  F([U g U] \cdot c) = (T_g \otimes \mathrm{id}_{\mathbb{C}})(F(c)),
\]
where \(F\) is `normalizedFullToRationalCohomology`, the action on the
left is that of `automorphicCharacterLevelCohomologyModule`, and \(T_g\)
is the `K`-linear operator `normalizedLevelCohomologyHecke U _ i g` on
the cohomology of the rational sections. The three steps commute with
the operators by `normalizedFullToSectionCohomology_hecke`,
`normalizedLevelCohomologyHecke_sectionsMap` and
`normalizedLevelCohomologyHecke_scalarComparison`.

## Absolutely irreducible coefficients

`subsingleton_automorphicCharacterLevelCohomology_of_eq_bot` states that
if \(W(\chi^{-1}) = \bot\), then `automorphicCharacterLevelCohomology` is
zero in every degree, since its coefficients are a tensor product with a
zero space.

`exists_rationalLevelComparison` assumes `hD` and that `ρ` is absolutely
irreducible: its point representation over the algebraic closure of `K`
is irreducible. It states that for every degree \(i\) there are a
finite-dimensional `K`-vector space \(M\), `K`-linear operators \(T_g\)
for the finite adelic points \(g\), and an injective complex linear map
\(f\) from `automorphicCharacterLevelCohomology` to
\(\mathbb{C} \otimes_K M\) with
\(f([U g U] \cdot v) = (T_g \otimes \mathrm{id}_{\mathbb{C}})(f(v))\).

The proof splits by `coefficientPositiveScalarCharacter_eq_bot_or_top`:
\(W(\chi^{-1})\) is \(\bot\) or \(\top\). If it is \(\bot\), the source
is zero and \(M = 0\) works. If it is \(\top\), take
\(M = H^i(G(\mathbb{Q}), \mathrm{Sect}_U(W))\), the operators
`normalizedLevelCohomologyHecke`, and
\(f = \) `normalizedFullToRationalCohomology` with `e` the coordinate
isomorphism of a basis of \(W\). \(M\) is finite-dimensional by
`normalizedLevelSections_scalarComparison`.

This is the per-character comparison hypothesis of
`SimilitudeCohomologicalHeckeRationalityReductionStatement`, proved as
`exists_rationalHeckeEmbedding_of_automorphicLevelComparison` in the
module `SimilitudeCohomologicalHeckeRationalityReduction`, for the
stabilizer `positiveRealScalarStabilizer C`.
