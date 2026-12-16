# Normalization of a reduced cover over a field

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.4.3, p. 60, uses the normalization of a reduced spectral curve.
Section 4.8, pp. 68–69, uses the normalizations of the cameral curve and of its
pullback to a splitting cover. The construction here concerns an individual
reduced scheme over a field. It does not assert simultaneous normalization in
families.

Given a reduced scheme `Y` of finite type over a field, `normalization` returns
an object `N` over `Y` together with `IsCurveNormalization N.hom`. The map is
finite, its source is normal and it restricts to an isomorphism over a dense
open in `Y` whose inverse image is dense in the source. No irreducibility of
`Y` is required.

The underlying morphism is `Scheme.stacksNormalization`. The finite type
hypothesis gives Noetherianity and the Nagata property. In particular the
irreducible components of quasi-compact opens form finite sets, and
`Scheme.isFinite_normalization` applies. The source is normal by
`Scheme.isNormal_normalizationScheme`. Reducedness of the target gives
birationality by `Scheme.isBirational_normalization`. Both schemes are
Noetherian, so both have finitely many irreducible components. Applying the
dense open isomorphism theorem for birational morphisms supplies the required
open in the target. Its inverse image contains every generic point because
birationality sends each generic point to a generic point and the open is
dense. Hence the inverse image is dense as well.

`normalizeCover` applies this construction to a finite reduced cover of a
scheme of finite type over a field. `cameralNormalization` specializes it to
`cameralCover X π a` for a field-valued parameter. The curve after base change
is of finite type over that field and the toral map `π` is finite. Reducedness
of the cameral cover is an explicit hypothesis, as required when restricting
the construction to the generically regular semisimple locus.
