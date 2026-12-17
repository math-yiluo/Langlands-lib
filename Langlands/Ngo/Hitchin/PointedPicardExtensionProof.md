# Extension of structure group on the pointed base

`pointedPicardExtension` proves
[`PointedPicardExtensionStatement`](PointedPicardExtension.md).
It identifies the morphism from the neutral model to
the full model in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.5, pp. 98–99. The two models supply the geometric modification formulas,
and the hypotheses on dual images encode the character descriptions of
Proposition 4.10.3. The finite kernel in Lemma 4.10.2 is outside this
comparison.

## The map on a geometric curve

Fix a geometric point \(t\). Both specialized groups are affine by the
respective `PicardModel.affine` hypotheses, and smoothness is preserved
by base change. For the specialized homomorphism \(i_t\),
`unique_extension` takes \(f_t\) to be `picardComponentsMap`.
`Along.exists_extension` supplies a target torsor and an equivariant map
for each source torsor. By `picardComponentsMap_class`, every such map
\(F'\to F\) gives \(f_t([F'])=[F]\). This also proves uniqueness. Each
source component has a representative by `picardClass_surjective`, and
any two proposed homomorphisms agree there by using the same extension.
This argument requires affineness of the neutral model only on the
individual curves.

## Compatibility on cocharacters

Interpolate the transitions for the neutral model on a framed square of
the pointed family and specialize the square and transitions to \(t\).
For a cocharacter \(\nu\), write \(g\) for the resulting overlap section.
Its character values are \(u^{\langle\chi,\nu\rangle}\), with \(u\) the
unit of this square. Apply `torsorModificationStatement` to the source
group embedded in itself by the identity. This produces a torsor \(F'\)
with sections \(s_U,s_D\) on the open and étale pieces satisfying
\(j^*s_D=g\cdot i^*s_U\), where \(i,j\) denote the two overlap maps.

Choose an extension \(\alpha:F'\to F\) from `IsPicardExtensionMap`.
Equivariance carries the two sections to sections of \(F\) satisfying

\[
  j^*(\alpha s_D)=i_t(g)\cdot i^*(\alpha s_U).
\]

This is `map_modification`. To evaluate \(i_t(g)\), `map_values` uses
naturality in the target of the pullback adjunction. The point over the
coefficient scheme corresponding to \(i_t(g)\) is the composite of the
point corresponding to \(g\) with the original group map. Thus
`CompatibleTorusCharts` gives exactly the same value for every character.
The two geometric modification formulas now identify the source and
target classes. In `map_label_on_square` this yields
\[
  f_t(q'_t(\nu))=f_t([F'])=[F]=q_t(\nu).
\]

## The sheaf morphism

`pointedPicardSheaves` gives open relations and `Realizes` for
both models. At each label, `cocharacterRelations` gives the inclusion
of the neutral relations in the full relations. Apply
`etaleFamilyComponentMap` to these systems with the equality on
cocharacters just proved. It gives a unique morphism acting by \(f_t\)
on stalks and on the component values of every section. It also gives
both directions of the characterization of such morphisms as epimorphisms
commuting with the two lattice projections.
