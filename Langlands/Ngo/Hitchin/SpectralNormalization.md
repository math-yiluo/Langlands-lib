# The spectral normalization space and its defect

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §5.1, pp. 90–91, considers the spectral family over the
open of generically regular semisimple parameters. This statement uses
its geometric input. Over a field the parameter scheme `A` is of finite
type, `Y` lies over `A`, and `π` maps `Y` over `A` to the family
\(A\times_k X\). `IsGenericallyEtaleCurveCover` requires a finite flat
surjection, étale over an open dense in every fibre of that smooth
projective family of geometrically connected curves. The assertion
applies to any cover of this form. Constructing the spectral cover from
the characteristic polynomial and verifying those hypotheses belong to
the linear model of §4.4.

`SpectralNormalizationStatement` asserts that all geometric fibres of
`Y` are reduced projective pure curves, admit normalizations in the sense
of §5.1.1, and that every such normalization of a geometric fibre is an
ordinary curve normalization. The universal object `M` over `B` represents
normalizations, with the cartesian uniqueness condition of
`NormalizationFamily.IsUniversal` on all parameter schemes. Its source
is projective over `B` as well as smooth and proper. The forgetful map
is separated and of finite type, with `B` of finite type over the field,
and gives a bijection on geometric points.

On `B` the number of connected components of the geometric fibres of the
universal normalized curve is locally constant. The finer description by
a finite étale scheme in `NormalizationComponentsStatement` applies using
the asserted reduced curve family and `M.normalization`. The function
`δ` on `A` is specified by `IsSpectralDelta` on **every** normalization
of every geometric fibre via the additive quotient sheaf. Its pullback
to `B` is locally constant. On `A` it has finite range, closed upper
level sets and locally closed level sets. This distinguishes components
of `B` whenever the values differ. No strict increase of the number of
components is claimed for a family with constant invariants.
