# A comparison slice in a nonempty open of affine space

This construction concerns the unpointed form of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6.6 and 8.8.7. Once the allowed parameters form a nonempty open in an affine space of sections subject to linear constraints, one may work inside a principal open and apply the [affine parameter estimate](ComparisonSlice.md).

`OpenParameter` consists of a separated finite type comparison base $Z$ over $k$, a nonempty open $U$ of finite dimensional affine space and a map $U\to Z$ over $k$. It only requires a map on the allowed parameters. Nonemptiness means existence of a scheme point, with no prescribed residue field.

`exists_basic` chooses a basic open $D(f)$ containing such a point and contained in $U$. In particular $f\ne 0$. For `geometricDomain`, extension to an algebraic closure commutes with localization. Before localization the extension is a polynomial ring over the algebraic closure, and the image of $f$ is nonzero by injectivity of scalar extension. The localization is therefore a domain. `inclusion` factors its spectrum through $U$, and `slice` composes with the given map to $Z$.

An algebra map from this localized algebra to an extension field $E$ gives a point `parameter` of $U$ over $E$. `sectionAt_parameter` identifies its image in $Z$ with the projection of the corresponding section of $Z_E$. By the universal property of the pullback the sections agree, so for finite $E$ their underlying finite points agree by `point_parameter`. This allows stable fibre identifications at parameters on the full open to be used on the smaller slice. For finite $k$, `points_large` obtains parameters on $U$ over every finite extension of sufficiently large degree.
